/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Lifts

/-!
# Functoriality of categories of lifts

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf`, together with a
commutative square of `S`-algebras and a fibre morphism `φ : F(x)|_Spec(B) ⟶ y`,
induces a functor of categories of lifts. The construction is compatible with
composition of 1-morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

/-- The morphism in `Over S` induced by an `S`-algebra map. -/
def specOverHom {S : Scheme.{u}} {R T : CommRingCat.{u}}
    {σR : Spec R ⟶ S} {σT : Spec T ⟶ S}
    (f : T ⟶ R) (hf : Spec.map f ≫ σT = σR) :
    Over.mk σR ⟶ Over.mk σT :=
  Over.homMk (Spec.map f) hf

/-- The category `Lift(x, A')` of lifts of a fibre object `x` over `Spec(A)` along an
`S`-algebra map `A' ⟶ A`. -/
abbrev liftCat {S : Scheme.{u}} {X : GroupoidsOver S}
    {A A' : CommRingCat.{u}} {σA : Spec A ⟶ S} {σA' : Spec A' ⟶ S}
    (x : X.p.Fiber (Over.mk σA)) (fA : A' ⟶ A)
    (hfA : Spec.map fA ≫ σA' = σA) :=
  UnderLift X.p (specOverHom fA hfA) x

end AlgebraicGeometry.GroupoidsOver
