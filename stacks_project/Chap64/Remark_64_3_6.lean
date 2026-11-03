/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.GeometricBaseChange
import StacksCheckRecall

/-!
# Absolute Frobenius versus base change of geometric Frobenius
-/

open AlgebraicGeometry CategoryTheory Scheme
open scoped AlgebraicGeometry

universe u

/- Remark 64.3.6. Over the original finite field `k`, geometric Frobenius is
definitionally the absolute Frobenius iterate, also for an étale object packaged
as `Over.mk (U.hom ≫ X.hom)`. After base change to `AlgebraicClosure k`, however,
the absolute iterate need not equal the base-changed geometric Frobenius over
`k`; they already differ for `Spec k`. The absolute iterate over the algebraic
closure is not an intrinsic finite-field geometric Frobenius there. -/

