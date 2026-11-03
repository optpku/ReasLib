/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection

/-!
# Quotients of meromorphic sections

The quotient of two nonzero meromorphic sections of the same invertible module is a function-field
unit. Its principal divisor measures the difference of the associated Weil divisors.
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsLocallyNoetherian X] [IsIntegral X]

end AlgebraicGeometry.Scheme
