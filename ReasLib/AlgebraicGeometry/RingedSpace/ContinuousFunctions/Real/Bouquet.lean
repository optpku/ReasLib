/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.ContinuousFunctions.Real.Sections
public import ReasLib.Topology.MetricSpace.RealBouquet
import Mathlib.Tactic.CrossRefAttribute

/-!
# Branch-supported sections on real bouquets

A continuous function on one real branch, normalized by its value at the origin, defines a
structure-module section supported on that branch.  Uniform local constancy near the common origin
makes the resulting family of section supports locally finite.
-/

@[expose] public section

open TopologicalSpace
open scoped Topology

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ContinuousFunctions.Real.Bouquet

variable {ι : Type u}

end AlgebraicGeometry.RingedSpace.ContinuousFunctions.Real.Bouquet
