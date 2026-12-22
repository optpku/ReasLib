/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import ReasLib.AlgebraicGeometry.Deformation.SquareZero
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts

/-!
# Lifts to trivial square-zero extensions

The type `Lift(x, A')` is the type of isomorphism classes of the fibered lift
category of `x` along `A' ⟶ A`. The trivial deformation of `x` to `Spec(A[M])` is
the selected reindexing of `x` along `Spec(A[M]) ⟶ Spec(A)`, and the associated
Type-valued functors send `M` to `Inf(x'_M/x)` and to `Lift(x, A[M])`.
-/

@[expose] public section

-- Public concrete constructions use private implementation declarations.
-- This visibility compatibility option keeps those declarations out of the public API.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Functor Limits ZeroObject
open TrivSqZeroExt

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- The trivial square-zero extension `A[M]` as a commutative ring object. -/
def trivSqZero (A : CommRingCat.{u}) (M : ModuleCat.{u} A) : CommRingCat.{u} :=
  .of (TrivSqZeroExt A M)

/-- The coefficient projection `A[M] ⟶ A`. -/
def trivSqZeroHom (A : CommRingCat.{u}) (M : ModuleCat.{u} A) :
    trivSqZero A M ⟶ A :=
  CommRingCat.ofHom (fstHom (A : Type u) A M).toRingHom

/-- The canonical section `A ⟶ A[M]`. -/
def trivSqZeroInl (A : CommRingCat.{u}) (M : ModuleCat.{u} A) :
    A ⟶ trivSqZero A M :=
  CommRingCat.ofHom (inlHom A M)

/-- The induced `S`-algebra map `A[M] ⟶ A[N]` of a linear map `M ⟶ N`. -/
def trivSqZeroMap (A : CommRingCat.{u}) {M N : ModuleCat.{u} A} (f : M ⟶ N) :
    trivSqZero A M ⟶ trivSqZero A N :=
  CommRingCat.ofHom (TrivSqZeroExt.map f.hom).toRingHom

/-- The structure morphism `Spec(A[M]) ⟶ S` obtained from the section `A ⟶ A[M]`. -/
def specTrivSqZero {A : CommRingCat.{u}} (σA : Spec A ⟶ S) (M : ModuleCat.{u} A) :
    Spec (trivSqZero A M) ⟶ S :=
  Spec.map (trivSqZeroInl A M) ≫ σA

/-- The morphism in `Over S` associated with the section `A ⟶ A[M]`. -/
def specOverInl {A : CommRingCat.{u}} (σA : Spec A ⟶ S) (M : ModuleCat.{u} A) :
    Over.mk (specTrivSqZero σA M) ⟶ Over.mk σA :=
  Over.homMk (Spec.map (trivSqZeroInl A M)) rfl

variable {X : GroupoidsOver S} {A : CommRingCat.{u}} {σA : Spec A ⟶ S}

/-- The trivial deformation of `x` to `Spec(A[M])`, as the selected reindexing along
the section `Spec(A[M]) ⟶ Spec(A)`. -/
def trivialDeformation (x : X.p.Fiber (Over.mk σA)) (M : ModuleCat.{u} A) :
    X.p.Fiber (Over.mk (specTrivSqZero σA M)) :=
  Chosen.reindexObj X.p (specOverInl σA M) x

end AlgebraicGeometry.GroupoidsOver
