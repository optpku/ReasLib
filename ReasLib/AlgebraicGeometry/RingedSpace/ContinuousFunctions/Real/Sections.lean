/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import Mathlib.Topology.Algebra.Ring.Real
public import ReasLib.Topology.Sheaves.ContinuousFunctions.Algebra
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Continuous functions as structure-module sections

This file connects a continuous map `X → ℝ` to the top-open value of the continuous-function
structure sheaf and then to the corresponding global section of its unit module sheaf.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped Topology

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ContinuousFunctions.Real

/-- A continuous function on `X`, restricted to the top open. -/
noncomputable def topValue (X : TopCat.{u}) (f : C(X, ℝ)) : C((⊤ : Opens X), ℝ) :=
  f.restrict (⊤ : Set X)

end AlgebraicGeometry.RingedSpace.ContinuousFunctions.Real
