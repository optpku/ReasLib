/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.FiniteComponents

/-!
# Meromorphic functions on locally Noetherian schemes

The local meromorphic denominators on a locally Noetherian scheme are precisely the
non-zero-divisors. Consequently, meromorphic-function stalks and affine sections have the
universal property of total quotient rings.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.MeromorphicFunction.Noetherian

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.MeromorphicFunction.Noetherian
