/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.Subdifferential.Inequality

/-!
# Concave subdifferentials in finite coordinates

`concaveSubdifferentialAt` defines the set of affine upper supporting slopes
of an extended-real function on `Fin n → ℝ`. A vector belongs to the set
when its negative, viewed as a linear functional by the dot-product pairing,
satisfies the lower supporting inequality for the negated function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 30.
-/

@[expose] public section

open scoped Matrix

/-- Concave affine supporting slopes, expressed in Euclidean coordinates. -/
def concaveSubdifferentialAt {n : ℕ} (g : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {xStar | dotProductEquiv ℝ (Fin n) (-xStar) ∈ subgradientInequalitySet (fun z => -g z) x}
