/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.Localization.TotalQuotient.Algebra
public import ReasLib.RingTheory.Normalization.Basic

@[expose] public section

/-!
# Flat base change of normalization

This leaf owns the canonical maps from a normalization and its tensor base change into the total
quotient ring of a flat algebra.  It does not assume that the target algebra is henselian or
complete; those specializations live in the neighboring `Henselian` and `Completion` leaves.
-/

universe u v

open scoped TensorProduct nonZeroDivisors

namespace Normalization.BaseChange

section

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

end

end Normalization.BaseChange
