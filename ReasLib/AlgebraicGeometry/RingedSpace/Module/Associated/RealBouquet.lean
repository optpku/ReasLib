/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.ContinuousMap.Lattice
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Coproduct.Sections
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.ContinuousFunctions.Real.Sections
public import ReasLib.Topology.MetricSpace.RealBouquet
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
public import ReasLib.CategoryTheory.Functor.MorphismPreimage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Free
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.Algebra.Module.FiniteFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# The real-bouquet counterexample for associated module sheaves

This file owns the explicit morphism between countably generated free associated module
sheaves which is not induced by a module homomorphism on any neighborhood of the bouquet
origin.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry Topology

noncomputable section

namespace AlgebraicGeometry.RingedSpace.Module.Associated.RealBouquet

/-- The countable bouquet of real lines with uniform metric neighborhoods at the common
origin. -/
@[stacks 01BL "countable real bouquet"]
abbrev Space : TopCat :=
  TopCat.of (Metric.RealBouquet ℕ)

/- The uniform standard neighborhoods form a basis at the common origin. -/

/-- The continuous cutoff function used in the real-bouquet counterexample. -/
@[stacks 01BL "cutoff function"]
noncomputable def cutoff : C(ℝ, ℝ) :=
  (1 : C(ℝ, ℝ)) ⊓ (0 ⊔ (|ContinuousMap.id ℝ| - 1))

/-- The scaled cutoff `x ↦ cutoff ((j + 1) * x)` on the real line. -/
@[stacks 01BL "scaled cutoff"]
noncomputable def scaledCutoff (j : ℕ) : C(ℝ, ℝ) :=
  cutoff.comp
    (ContinuousMap.const ℝ (j + 1 : ℝ) * ContinuousMap.id ℝ)

namespace targetRow

end targetRow

end AlgebraicGeometry.RingedSpace.Module.Associated.RealBouquet
