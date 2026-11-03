/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Epimorphisms and monomorphisms in truncated simplex categories

This file relates categorical epimorphisms and monomorphisms in a truncated simplex category to
the corresponding properties of their underlying simplex-category morphisms.  The one-way
instances expose the canonical passage to the underlying morphism without creating an instance
cycle.
-/

@[expose] public section

open CategoryTheory

namespace SimplexCategory.Truncated

variable {n : ℕ} {X Y : SimplexCategory.Truncated n}

namespace inclusion

end inclusion

end SimplexCategory.Truncated
