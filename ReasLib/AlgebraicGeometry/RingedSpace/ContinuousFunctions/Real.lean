/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Limits
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.Topology.Sheaves.ContinuousFunctions.Real
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ringed spaces of continuous real-valued functions

This file bundles the sheaf of continuous real-valued functions on a topological space as a ringed
space.  The algebra-valued sheaf remains the canonical construction; `ringedSpace` only forgets its
`ℝ`-algebra structure to a commutative-ring-valued sheaf.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ContinuousFunctions.Real

end AlgebraicGeometry.RingedSpace.ContinuousFunctions.Real
