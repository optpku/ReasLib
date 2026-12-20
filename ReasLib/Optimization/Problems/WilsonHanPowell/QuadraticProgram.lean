/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.WilsonHanPowell
public import ReasLib.Optimization.Problems.QuadraticProgram

/-!
# Quadratic program for a Wilson–Han–Powell subproblem

A symmetric model matrix allows the Wilson–Han–Powell direction problem
to be represented as a `QuadraticProgram`. The linear term is read in
Euclidean coordinates, and the negatives of the equality and inequality
offsets become the right-hand sides of the corresponding constraints.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 12.
-/

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.WilsonHanPowellSubproblem

variable {n me mi : ℕ}

/-- A symmetric Wilson–Han–Powell model defines a quadratic program with right-hand sides `-ceq` and `-cineq`, so that the source constraints
`Aeq.mulVec d + ceq = 0` and `0 ≤ Aineq.mulVec d + cineq` become
`Aeq.mulVec x = -ceq` and `-cineq ≤ Aineq.mulVec x`. -/
abbrev toQuadraticProgram
    (P : WilsonHanPowellSubproblem n me mi) (hB : P.B.IsSymm) :
    QuadraticProgram n me mi where
  G := P.B
  hG_symm := hB
  g := WithLp.toLp 2 P.g
  Aeq := P.Aeq
  beq := WithLp.toLp 2 (-P.ceq)
  Aineq := P.Aineq
  bineq := WithLp.toLp 2 (-P.cineq)

end ReasLib.Optimization.WilsonHanPowellSubproblem
