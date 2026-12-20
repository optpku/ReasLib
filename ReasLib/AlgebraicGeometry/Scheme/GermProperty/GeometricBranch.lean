/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.LocalRing.Branches
public import ReasLib.AlgebraicGeometry.Scheme.GermProperty.LocalRing

/-!
# Geometric branch properties of scheme germs

The property that a scheme stalk has a specified finite geometric branch number
is smooth local.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.GermProperty

/-- The germ property `P_n`: the stalk has geometric branch number `n`. -/
abbrev geometricBranchEq (n : ℕ) : GermProperty.{u} :=
  ofLocalRing (hasGeometricBranchNumber n)

end AlgebraicGeometry.GermProperty
