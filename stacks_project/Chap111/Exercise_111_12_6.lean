/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.Submodule
import StacksCheckRecall

@[expose] public section

universe u v

open scoped ENat

namespace Submodule

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable (N : Submodule R M)

variable [IsNoetherianRing R] [Module.Finite R M]

/- Exercise 111.12.6 (1): if `(R, m)` is a Noetherian local ring, `M` is a finite
`R`-module with `(2 : ℕ∞) ≤ moduleDepth R M`, and `N ≠ ⊥`, then
`(1 : ℕ∞) ≤ moduleDepth R N`. -/

/- Exercise 111.12.6 (2): if `(R, m)` is a Noetherian local ring, `M` is a finite
`R`-module with `(2 : ℕ∞) ≤ moduleDepth R M`, and `N ≠ ⊥`, then
`moduleDepth R N = 1` if and only if `moduleDepth R (M ⧸ N) = 0`. -/

/- Exercise 111.12.6 (3): the concrete submodule witness
`N' = comap N.mkQ ((maximalIdeal R).primaryComponent (M ⧸ N))` contains `N`. -/

/- Exercise 111.12.6 (4): for the concrete witness
`N' = comap N.mkQ ((maximalIdeal R).primaryComponent (M ⧸ N))`, the finite length
concerns the relative quotient `N' ⧸ N`, represented by `N.submoduleOf N'`. -/

/- Exercise 111.12.6 (5): the same concrete witness `N'` has depth at least two,
completing the requested finite-relative-length enlargement. -/

end Submodule
