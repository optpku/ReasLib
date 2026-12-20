/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib

/-!
# Zero level sets

`hypersurfaceDefinedBy` takes a real-valued function on real tuples and
returns the set of tuples where it vanishes. The definition applies to
arbitrary functions.
-/

@[expose] public section
namespace ReasLib

/-- The zero level set of a scalar function `g : Fin n → ℝ → ℝ`, viewed as a hypersurface. -/
def hypersurfaceDefinedBy (n : ℕ) (g : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | g x = 0}

end ReasLib
