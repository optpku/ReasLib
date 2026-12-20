/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Nagata.Basic
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.FormalFiber.Serre

/-!
# Infinitesimal fibres over a local ring

For a scheme over `Spec R`, where `R` is local with maximal ideal `𝔪`,
`InfinitesimalFiber.stage` is the base change to `Spec (R ⧸ 𝔪 ^ n)` for
positive `n`. The two projections give the map to the original scheme and the
structure morphism over the quotient ring.

A closed subset of the original scheme pulls back to each stage, together with its
open complement. On the first stage, a module on this open complement can be pushed
forward to the original scheme either by ordinary direct image along the open
immersion or by taking its first higher direct image, followed in both cases by
pushforward along the fibre inclusion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.InfinitesimalFiber

/-- The positive infinitesimal fibre of `f` cut out by the `n`th power of the maximal ideal. -/
noncomputable def stage {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (n : ℕ+) : Scheme :=
  pullback f (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ (n : ℕ)))))

/-- The projection from the positive infinitesimal fibre to the ambient scheme. -/
noncomputable def inclusion {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (n : ℕ+) :
    stage f n ⟶ X :=
  pullback.fst f (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ (n : ℕ)))))

/-- The structure morphism of the positive infinitesimal fibre to its quotient base. -/
noncomputable def toSpec {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (n : ℕ+) :
    stage f n ⟶ Spec (CommRingCat.of
      (R ⧸ (IsLocalRing.maximalIdeal R) ^ (n : ℕ))) :=
  pullback.snd f (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ (n : ℕ)))))

/-- The open complement of a closed subset on a positive infinitesimal fibre. -/
noncomputable def openComplement {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (Z : Closeds X) (n : ℕ+) :
    (stage f n).Opens :=
  (inclusion f n ⁻¹ᵁ (Z.compl : X.Opens))

/-- The inverse image of a closed subset on a positive infinitesimal fibre. -/
noncomputable def closedSubset {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (Z : Closeds X) (n : ℕ+) :
    Closeds (stage f n) :=
  Z.preimage (inclusion f n).continuous

/-- The pushforward to `X` of a module on the open complement in the first fibre. -/
noncomputable def pushforwardFromOpen {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (Z : Closeds X)
    (F₁ : (Scheme.Opens.toScheme (openComplement f Z 1)).Modules) : X.Modules :=
  (Scheme.Modules.pushforward (inclusion f 1)).obj
    ((Scheme.Modules.pushforward (Scheme.Opens.ι (openComplement f Z 1))).obj F₁)

/-- The pushforward to `X` of the degree-one higher direct image on the first fibre. -/
noncomputable def higherDirectImageFromOpen {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (Z : Closeds X)
    (F₁ : (Scheme.Opens.toScheme (openComplement f Z 1)).Modules) : X.Modules :=
  (Scheme.Modules.pushforward (inclusion f 1)).obj
    (RingedSpace.Hom.higherDirectImageModule
      (Scheme.Opens.ι (openComplement f Z 1)).toShHom F₁ 1)

end AlgebraicGeometry.Scheme.InfinitesimalFiber
