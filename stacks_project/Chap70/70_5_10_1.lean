/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineComparison
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

/- 70.5.10.1: specialize to `X = X_i`, the affine scheme `U = U_i`, and
`A = O_{X_i}(X_i)`, with its canonical morphism `p : X_i ⟶ Spec(A_i)`.
The descended polynomials `g` define `B_i`, and the chosen sections `h` satisfying
these relations define `U_i ⟶ Spec(B_i)` by quotient evaluation. This is the
displayed commutative diagram; cartesianness is a later deduction. -/

