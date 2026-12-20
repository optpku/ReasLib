/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import ReasLib.Topology.Category.TopCat.Subset

/-!
# Cocontinuity of restriction to a subspace

This leaf records the density obstruction to cocontinuity of the inverse-image
functor on opens, together with the punctured-real counterexample.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open TopologicalSpace.Opens

universe u

namespace TopologicalSpace.Opens

end TopologicalSpace.Opens

namespace TopCat.Subset

/-- The punctured real line, regarded as a subset of `TopCat.of ℝ`. -/
def puncturedReal : Set (TopCat.of ℝ) := ({0} : Set ℝ)ᶜ

end TopCat.Subset
