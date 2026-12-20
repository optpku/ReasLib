/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Clopen fibers of locally constant functions

For a locally constant function from a topological space to the natural numbers,
each point has a neighborhood on which the function is constant. The fiber over
a given value and its complement are therefore open. `LocallyConstant.fiberClopen`
packages the fiber as a clopen subset.
-/

@[expose] public section

open TopologicalSpace

universe u

namespace LocallyConstant

variable {X : Type u} [TopologicalSpace X]

/-- The clopen locus on which a locally constant natural-valued function equals `n`. -/
def fiberClopen (d : LocallyConstant X ℕ) (n : ℕ) : Clopens X :=
  ⟨{x : X | d x = n}, d.isLocallyConstant.isClopen_fiber n⟩

end LocallyConstant
