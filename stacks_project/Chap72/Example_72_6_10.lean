/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution.ClassGroup
import StacksCheckRecall

/-!
# Example 72.6.10

The affine-line involution space is smooth over `k`, Noetherian and integral of
dimension one, and has Weil divisor class group `ℤ/2ℤ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

universe u

/- (1) the algebraic space is smooth over its base field in the
étale-square sense. -/

/- (2) the descended squaring morphism is a universal homeomorphism. -/

/- (3) the morphism is an isomorphism away from the origin. -/

/- (4) the Noetherian atlas and quasi-compact diagonal certify
Noetherianity of the quotient. -/

/- (5) the integral atlas and quasi-compact diagonal certify
integrality of the quotient via the étale-surjective atlas. -/

/- (6) the étale-local dimension is one. -/

/- (7) prime divisors are the closed points, indexed on the target
affine line through the universal homeomorphism. -/

/- (8) the fibre over the origin has exactly one field-valued point. -/

/- (9) every closed point away from the origin has zero divisor class. -/

/- (10) the divisor of the target coordinate is twice the origin. -/

/- Example 72.6.10 (11): the origin class identifies the divisor class group with ℤ/2ℤ. -/

