/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Span rank and kernels of linear maps

@stack 05WI
-/

@[expose] public section

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] [Nontrivial R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end LinearMap
