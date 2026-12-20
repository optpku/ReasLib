/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberRank
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank

@[expose] public section

/-!
# Vector bundles in a single derived degree

This file defines properties asserting that a derived module is recovered from one cohomology
sheaf, which is finite locally free with either a prescribed rank or a pointwise rank bound.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X : Scheme.{u}}

/-- The property that a derived module is its degree-`i` cohomology sheaf, with that sheaf
finite locally free of constant integer fiber rank `r`. -/
def vectorBundleOfRankInDegree (i r : ℤ) :
    ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace) :=
  fun E ↦
    IsIsomorphic E
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules i).obj
          (RingedSpace.ModuleDerived.cohomologySheaf E i)) ∧
      (RingedSpace.ModuleDerived.cohomologySheaf E i).IsFiniteLocallyFree ∧
      ∀ x : X,
        Scheme.Modules.fiberRank (RingedSpace.ModuleDerived.cohomologySheaf E i) x = r

/-- Object-level spelling of membership in `vectorBundleOfRankInDegree`. -/
abbrev IsVectorBundleOfRankInDegree
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (i r : ℤ) : Prop :=
  vectorBundleOfRankInDegree i r E

/-- The property that a derived module is recovered from its degree-`i` cohomology sheaf,
which is finite locally free and has pointwise fiber rank strictly less than `p`. -/
def vectorBundleOfRankLTInDegree (i : ℤ) (p : ℕ) :
    ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace) :=
  fun E ↦
    IsIsomorphic E
        ((DerivedCategory.singleFunctor X.toRingedSpace.Modules i).obj
          (RingedSpace.ModuleDerived.cohomologySheaf E i)) ∧
      (RingedSpace.ModuleDerived.cohomologySheaf E i).IsFiniteLocallyFree ∧
      ∀ x : X,
        Scheme.Modules.fiberFinrank (RingedSpace.ModuleDerived.cohomologySheaf E i) x < p

/-- Object-level spelling of membership in `vectorBundleOfRankLTInDegree`. -/
abbrev IsVectorBundleOfRankLTInDegree
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (i : ℤ) (p : ℕ) : Prop :=
  vectorBundleOfRankLTInDegree i p E

end AlgebraicGeometry.Scheme.ModuleDerived
