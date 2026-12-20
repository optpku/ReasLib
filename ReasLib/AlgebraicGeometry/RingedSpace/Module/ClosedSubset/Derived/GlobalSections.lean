/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived global sections on a closed subset

For a ringed space `X` and a bundled closed subset `Z`, this file separates two constructions:

* `ClosedSubset.GlobalSections` derives global sections of modules living on `Z`, with values in
  modules over `Γ(X, 𝒪_X)`;
* `ClosedSubset.GlobalSectionsWithSupport` derives global sections of ambient modules supported
  on `Z`.

The comparison morphisms are built from the universal property of right derived functors. The
underived and derived forget-support morphisms are owned here rather than reconstructed from a
particular derived adjunction presentation.
-/

@[expose] public section

open CategoryTheory ComplexShape TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset

variable (X : RingedSpace.{u}) (Z : Closeds X)

namespace GlobalSections

/-- Global sections of a module on `Z`, regarded as a module over `Γ(X, 𝒪_X)`. -/
@[stacks 0G70 "closed-subset module global sections"]
abbrev functor :
    RingedSpace.ClosedSubset.Modules X Z ⥤ ModuleCat (globalSectionsRing X) :=
  RingedSpace.ClosedSubset.pushforward X Z ⋙ moduleGlobalSectionsFunctor X

section AmbientComparison

end AmbientComparison

end GlobalSections

namespace GlobalSectionsWithSupport

/-- Global sections of an ambient module sheaf supported on `Z`. -/
@[stacks 0G70 "module global sections with support"]
abbrev functor : X.Modules ⥤ ModuleCat (globalSectionsRing X) :=
  SectionsWithSupport.functor X Z ⋙ GlobalSections.functor X Z

section Comparisons

end Comparisons

end GlobalSectionsWithSupport

/-- Scoped notation for global sections supported on a bundled closed subset. -/
scoped[RingedSpaceClosedSupport] notation3:max "Γₛ[" Z "]" =>
  AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport.functor _ Z

open scoped RingedSpaceClosedSupport

end AlgebraicGeometry.RingedSpace.ClosedSubset
