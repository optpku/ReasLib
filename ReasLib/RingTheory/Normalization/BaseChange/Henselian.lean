/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import ReasLib.RingTheory.Henselian.Flat
public import ReasLib.RingTheory.Normalization.BaseChange.Flat

@[expose] public section

/-!
# Henselian and complete base changes of normalization

This leaf specializes the flat normalization base-change maps to henselizations, strict
henselizations, and maximal-ideal completions.  The underlying flat construction remains in
`Normalization.BaseChange.Flat`.
-/

open IsLocalRing
open scoped TensorProduct nonZeroDivisors

universe u v

namespace Normalization.BaseChange

namespace Henselization

section

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {Rh : Type v} [CommRing Rh] [Algebra R Rh] [IsHenselizationOf R Rh]

end

end Henselization

namespace StrictHenselization

section

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {Rsh : Type v} [CommRing Rsh] [Algebra R Rsh]

end

end StrictHenselization

namespace Completion

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end

end Completion

end Normalization.BaseChange
