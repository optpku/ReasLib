/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import ReasLib.Topology.Sheaves.ContinuousFunctions.Algebra

/-!
# Sheaf of continuous real-valued functions

This module specializes the generic `CommAlgCat`-valued continuous-functions construction to
`ℝ`.  The generic owner is `Topology.Sheaves.ContinuousFunctions.Algebra`; these names retain the
standard real-valued presentation used by geometry applications.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe v

namespace TopCat.ContinuousFunctions.Real

end TopCat.ContinuousFunctions.Real
