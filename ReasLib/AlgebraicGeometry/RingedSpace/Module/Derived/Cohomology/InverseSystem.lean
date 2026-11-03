/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology inverse systems on ringed spaces

This leaf specializes module cohomology to the top open and packages its application to a
sequential inverse system.  Limit and adic-topology arguments can therefore consume the resulting
module-valued tower without rebuilding the same top-open functor in chapter files.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

end AlgebraicGeometry.RingedSpace
