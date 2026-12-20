/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Lower-Universe Initial Segments of Cardinals

This module packages the cardinals in one universe whose lifts are bounded by a cardinal in
another universe.  The direct subtype avoids exposing a chosen supremum or shrink model to
downstream users.
-/

universe w z

namespace Cardinal

/-- The lower-universe cardinals whose lifts are bounded by `kappa`. -/
@[stacks 079E "lower cardinal initial segment"]
def LowerInitialSegment (kappa : Cardinal.{z}) :=
  { c : Cardinal.{w} // Cardinal.lift.{z} c ≤ Cardinal.lift.{w} kappa }

namespace LowerInitialSegment

end LowerInitialSegment

end Cardinal
