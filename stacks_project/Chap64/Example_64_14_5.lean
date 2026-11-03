/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.EllipticMulBy
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.AlgebraicCycle AlgebraicGeometry.RelativePicard
open AlgebraicGeometry.AbelianVariety AlgebraicGeometry.Curve
open scoped AlgebraicGeometry CategoryTheory MonObj

noncomputable section

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (E : SchemeOverField k) [Curve E] [Smooth E.hom] 
  [GrpObj E] [AbelianVariety E]

/- 03U2::statement_repair::2. Example 64.14.5. For integer multiplication on an elliptic curve, the Jacobian
pullback is multiplication by the same integer and has trace `2 * n`; the curve
endomorphism has degree `n.natAbs ^ 2`. Fixed points are `(n - 1)`-torsion, and
the fixed-point count uses local intersection multiplicities. Substituting the
fixed-point formula into Weil's formula gives the displayed integer identity
`(n - 1) ^ 2 = 1 - 2 * n + n ^ 2`. -/

-- This holds for generalized points and specializes to rational points when X is the unit scheme.

