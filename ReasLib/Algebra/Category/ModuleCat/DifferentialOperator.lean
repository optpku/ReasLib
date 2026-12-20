/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.Algebra.Module.DifferentialOperator.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential operators between bundled modules

This file lifts the scalar-commutator definition of a differential operator to
`ModuleCat`.  The source and target retain their `S`-module structures, while
the morphism is linear only after restriction along `f : R →+* S`.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace ModuleCat

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable (f : R →+* S) {M N L : ModuleCat.{w} S}

/-- An `R`-linear morphism between scalar restrictions of `S`-modules has
differential-operator order at most `k` when its underlying linear map has that
order relative to the retained `S`-actions. -/
@[stacks 09CI "bundled-module differential operators"]
def IsDifferentialOperatorOfOrder
    (D : (restrictScalars f).obj M ⟶ (restrictScalars f).obj N) (k : ℕ) : Prop :=
  D.hom.IsDifferentialOperatorOfOrder S k

namespace IsDifferentialOperatorOfOrder

end IsDifferentialOperatorOfOrder

namespace DifferentialOperators

/-- The `S`-submodule of morphisms between scalar restrictions that are differential operators
of order at most `k`. -/
@[stacks 09CI "bundled operators of bounded order"]
noncomputable def submodule (f : R →+* S) (M : ModuleCat.{w} S) (k : ℕ)
    (N : ModuleCat.{w} S) :
    Submodule S ((restrictScalars f).obj M ⟶ (restrictScalars f).obj N) :=
  (differentialOperatorsOrderLESubmodule R S ((restrictScalars f).obj M) k
    ((restrictScalars f).obj N)).comap ModuleCat.homLinearEquiv.toLinearMap

/-- Bundled differential operators of order at most `k` between two `S`-modules, relative to an
explicit ring homomorphism `f : R →+* S`. -/
abbrev ofOrder (f : R →+* S) (M : ModuleCat.{w} S) (k : ℕ)
    (N : ModuleCat.{w} S) : Type _ :=
  submodule f M k N

/-- The module of differential operators of order at most `k`, bundled in `ModuleCat S`. -/
noncomputable abbrev module (f : R →+* S) (M : ModuleCat.{w} S) (k : ℕ)
    (N : ModuleCat.{w} S) :
    ModuleCat.{w} S :=
  ModuleCat.of S (ofOrder f M k N)

/-- The restricted-scalar module morphism underlying a bundled differential operator. -/
abbrev toHom {f : R →+* S} {M N : ModuleCat.{w} S} {k : ℕ}
    (D : ofOrder f M k N) :
    (restrictScalars f).obj M ⟶ (restrictScalars f).obj N :=
  D.1

/-- Bundle a restricted-scalar morphism together with its differential-operator order bound. -/
def ofHom {f : R →+* S} {M N : ModuleCat.{w} S} {k : ℕ}
    (D : (restrictScalars f).obj M ⟶ (restrictScalars f).obj N)
    (hD : IsDifferentialOperatorOfOrder f D k) : ofOrder f M k N :=
  ⟨D, hD⟩

namespace moduleFunctor

end moduleFunctor

namespace sourceModuleFunctor

end sourceModuleFunctor

end DifferentialOperators

end ModuleCat
