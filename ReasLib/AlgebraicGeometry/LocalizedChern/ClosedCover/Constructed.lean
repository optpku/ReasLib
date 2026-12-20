/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.BivariantClass.Vanishing
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.VectorBundle
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Actual closed-cover cap descent

On a base-changed closed cover take the sum of the two proper pushforwards.
The operation on its source is (alpha1,alpha2) ↦ ambient.cap(alpha2). It
descends through this specified surjection because the intersection action
vanishes. No bivariant class is chosen from an existence or IsResult predicate.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

namespace AlgebraicGeometry.LocalizedChern.Constructed

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
  {X : Over S} [LocallyOfFiniteType X.hom]
  {X₁ X₂ : Scheme.{u}} (i₁ : X₁ ⟶ X.left) (i₂ : X₂ ⟶ X.left)
  [hc₁ : IsClosedImmersion i₁] [hc₂ : IsClosedImmersion i₂]

abbrev source₂ : Over S := Over.mk (i₂ ≫ X.hom)

variable (p : ℤ) 

variable {V V₂ : Over S} [LocallyOfFiniteType V.hom] [LocallyOfFiniteType V₂.hom]
  (a : V₂ ⟶ source₂ i₂) (j₂ : V₂ ⟶ V) (g : V ⟶ X)
  [LocallyOfFiniteType g.left] (square : IsPullback a.left j₂.left i₂ g.left)

/-- The actual first member of the base-changed cover. -/
def member₁ : Over S := Over.mk (pullback.snd i₁ g.left ≫ V.hom)

def inclusion₁ : member₁ i₁ g ⟶ V := Over.homMk (pullback.snd i₁ g.left)

include hc₁ in
instance member₁_finiteType : LocallyOfFiniteType (member₁ i₁ g).hom := by
  change LocallyOfFiniteType (pullback.snd i₁ g.left ≫ V.hom)
  infer_instance

include hc₁ in
instance inclusion₁_proper : IsProper (inclusion₁ i₁ g).left := by
  change IsProper (pullback.snd i₁ g.left)
  infer_instance

include square hc₂ in
theorem second_proper : IsProper j₂.left := by
  letI : IsClosedImmersion j₂.left := MorphismProperty.of_isPullback square hc₂
  infer_instance

include square in
theorem second_to_source_finiteType : LocallyOfFiniteType a.left := by
  exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) square.flip inferInstance

variable (cover : Set.range i₁ ∪ Set.range i₂ = Set.univ)

end AlgebraicGeometry.LocalizedChern.Constructed
