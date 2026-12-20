/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections with support of closed-subset pushforwards

This leaf records the degree-zero closed-subset objects used to compute derived sections with
support after exact pushforward.  The primary surface uses derived direct image; a companion
statement retains the underived-single presentation used in source-facing calculations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.Pushforward

variable (X : RingedSpace.{u}) (Z : Closeds X)

/-- A closed-subset module regarded as a degree-zero derived object. -/
@[stacks 0A3B "degree-zero closed-subset derived module"]
abbrev single (M : RingedSpace.ClosedSubset.Modules X (Z : Set X)) :
    ModuleDerived X Z :=
  (DerivedCategory.singleFunctor
    (RingedSpace.ClosedSubset.Modules X (Z : Set X)) 0).obj M

end AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.Pushforward
