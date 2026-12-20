/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameLabels
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.DegreeExtension
public import ReasLib.NumberTheory.Padics.PrimeTo.Basic

/-! The tame fundamental-group degree extension of the multiplicative group over a prime field. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
noncomputable section

namespace MultiplicativeGroupTame
variable (p : ℕ) [Fact p.Prime]

/-- The closed points of a specified positive degree on the multiplicative group over the prime field. -/
abbrev sourcePoints (d : ℕ+) := points (ZMod p) d

end MultiplicativeGroupTame
