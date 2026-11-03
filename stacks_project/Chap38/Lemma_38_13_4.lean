/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak.Fiber.Localization
public import stacks_project.Chap38.Lemma_38_13_3
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w x y

namespace weaklyAssociatedPrimes.Fiber

/- Lemma 38.13.4: if `R → S` is essentially of finite type and the `R`-flat
`S`-module `N` is a localization of a finite `S`-module, then the weakly associated
primes of `N ⊗[R] M` are the images of the associated primes of its fibers over
the weakly associated primes of `M`. -/

/- The pointwise membership criterion underlying the fiberwise equality. -/

end weaklyAssociatedPrimes.Fiber
