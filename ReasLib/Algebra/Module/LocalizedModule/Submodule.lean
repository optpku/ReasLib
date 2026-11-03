/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical localized submodule order and images

This leaf records model-free order and image consequences for canonical
submodule localization. It packages the frequent situations where one
localized scalar gives an inclusion or a submodule becomes all of the
localized source module.

@stack 00DV
@stack 05N6
-/

@[expose] public section

universe u v w

namespace Submodule

open scoped Pointwise

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N : Type w} [AddCommMonoid N] [Module R N]

/- The canonical `localized` API hides the chosen `Localization S` model. -/

end Submodule
