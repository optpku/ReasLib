/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.LinearAlgebra.LinearMap.Factorisation.Projective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of modules over a quotient ring

Let `p` be a morphism from a scheme `X` to the spectrum of a commutative ring
`A`. For an ideal `I` and a natural number `n`, `QuotientPullback.functor`
sends an `A ⧸ I ^ n`-module to a module sheaf on `X`. It restricts scalars
along the quotient map, takes the associated sheaf on `Spec A`, and
pulls that sheaf back along `p`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open CategoryTheory.MonoidalClosed
open CategoryTheory.Functor
open CategoryTheory.Functor.LaxMonoidal
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.QuotientPullback

/-- Pullback of quotient modules to a scheme over the corresponding affine spectrum. -/
abbrev functor
    {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of A)) (n : ℕ) :
    ModuleCat.{u} (A ⧸ I ^ n) ⥤ X.Modules :=
  ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ n)) ⋙
    tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.pullback p

end AlgebraicGeometry.Scheme.Modules.QuotientPullback
