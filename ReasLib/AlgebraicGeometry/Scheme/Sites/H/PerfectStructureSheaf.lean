/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.PerfectStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.FppfComparison
public import ReasLib.CategoryTheory.Sites.TopologyComparison.AbsoluteDerived
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Perfect structure sheaf and the h-to-fppf derived image

This module states the essential-image property of the perfect structure sheaf
on the big fppf site.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.GrothendieckTopology
open CategoryTheory.GrothendieckTopology.Derived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.H

end AlgebraicGeometry.Scheme.H

end
