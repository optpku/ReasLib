/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.ContentIdeal
public import ReasLib.RingTheory.Flatness.MittagLeffler.SupportingSubmodule
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Content ideals in flat Mittag-Leffler modules

@stack 0ASD
-/

open scoped TensorProduct

universe u v

namespace Module.MittagLeffler

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]

-- Proof strategy: apply `exists_least_tensorSupport` to `(TensorProduct.lid A M).symm x` with
-- the finite free module `A`, identify submodules of `A` with ideals, and use
-- `Ideal.subtype_rTensor_range` to rewrite the least-support condition as `IsContentIdeal x I`.

-- Proof strategy: combine `exists_contentIdeal x` with `IsContentIdeal.unique`.

end Module.MittagLeffler
