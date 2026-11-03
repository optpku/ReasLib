/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.Dimension
public import ReasLib.CategoryTheory.Preadditive.CompactObject.Relative
public import ReasLib.CategoryTheory.Sites.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compactness of perfect derived modules on ringed sites

The cofinal finite-covering hypothesis controls coproducts whose apex is bounded below.  A finite
cohomological-dimension bound at a quasi-compact terminal object upgrades this relative statement
to ordinary compactness.
-/

@[expose] public section

-- Keep these operations on the already specified canonical derived-category model.
-- Local instance justification (defeq pin): ModuleDerived and DerivedCategory.Q must elaborate to the same bundled-ringed-site standard localization; enable the existing reducible moduleCat_hasDerivedCategory owner only for these module comparisons.

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

variable  [UnivLE.{max u v, w}]

namespace IsPerfect

end IsPerfect

end RingedSite.Hom.ModuleDerived

end
