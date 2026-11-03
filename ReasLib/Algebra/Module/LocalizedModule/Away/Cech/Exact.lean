/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalProperties.Exactness
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of the Principal-Open Cech Complex

Mathlib's localized-span criterion detects exactness after restriction to a
principal-open cover.  This leaf specializes that criterion to the explicit
Cech maps from `LocalizedModule.Away.Cech`.
-/

@[expose] public section

universe u v w

namespace LocalizedModule.Away.Cech

variable {R : Type u} [CommSemiring R]
variable {ι : Type w}

end LocalizedModule.Away.Cech
