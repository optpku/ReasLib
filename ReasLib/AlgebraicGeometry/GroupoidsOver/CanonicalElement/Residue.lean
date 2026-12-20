/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.KaehlerSquareZero
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Slice.Basic
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import Mathlib.RingTheory.FiniteType

/-!
# Canonical elements and residue tangent spaces

The differential section parametrizes affine residue tangent vectors. Restriction
of the canonical element agrees with the tangent map induced by a fibre object.
-/

@[expose] public section

-- The restriction map uses a private comparison of residue fibre objects.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Functor
open FiberedCategoryOver.Groupoids
open TrivSqZeroExt

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

/-- The coefficient ring as a module over the source ring by restriction of scalars. -/
def residueModule {A : CommRingCat.{u}} {k : Type u} [CommRing k]
    (π : A ⟶ CommRingCat.of k) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars π.hom).obj (ModuleCat.of k k)

/-- The residue coefficient module is restriction of scalars of the regular module. -/
theorem residueModule_eq {A : CommRingCat.{u}} {k : Type u} [CommRing k]
    (π : A ⟶ CommRingCat.of k) :
    residueModule π = (ModuleCat.restrictScalars π.hom).obj (ModuleCat.of k k) := rfl

variable {S : Scheme.{u}} {Λ A : CommRingCat.{u}} (v : Λ ⟶ A)
variable {σΛ : Spec Λ ⟶ S} {σA : Spec A ⟶ S} (hv : Spec.map v ≫ σΛ = σA)
variable (u0 : Spec A) (π : A ⟶ (Spec A).residueField u0)

variable {X : GroupoidsOver S} (x : X.p.Fiber (Over.mk σA))

end AlgebraicGeometry.GroupoidsOver
