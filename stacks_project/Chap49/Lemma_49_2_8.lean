/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.AssociatedPrime
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u v

/- Lemma 49.2.8: for a quasi-finite homomorphism `A → B` of Noetherian rings, the
associated primes of the relative dualizing `B`-module are exactly the primes of `B`
lying over associated primes of `A`. -/

