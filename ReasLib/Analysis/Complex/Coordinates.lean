/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Finite complex coordinate spaces

The scope `Complex.FiniteDimensional` provides notation for the Euclidean
space of complex vectors indexed by `Fin n` and for rectangular complex
matrices indexed by two finite coordinate sets.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 5.
-/

public section

namespace Complex.FiniteDimensional

/-- Scoped notation for the finite complex Euclidean coordinate space `ℂ^n`. -/
scoped notation "ℂ^[" n "]" => EuclideanSpace ℂ (Fin n)

/-- Scoped notation for complex-valued `n_x × n_y` arrays with finite
coordinate sets. -/
scoped notation "ℂ^[" n_x ", " n_y "]" => Matrix (Fin n_x) (Fin n_y) ℂ

end Complex.FiniteDimensional
