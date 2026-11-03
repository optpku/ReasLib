/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.Cokernel.ArtinRees
import StacksCheckRecall

/-!
# Lemma 15.4.2: associated graded cokernels under perturbation

The explicit quotient construction and its degree-preserving
`Ideal.AssociatedGraded.ring I`-linear equivalence are owned by
`Ideal.AssociatedGraded.Cokernel`.

@stack 07VF
-/

@[expose] public section

open scoped Pointwise

universe u v w x

noncomputable section

namespace Ideal.AssociatedGraded.Cokernel

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {L : Type v} [AddCommGroup L] [Module A L] [Module.Finite A L]
variable {M : Type w} [AddCommGroup M] [Module A M] [Module.Finite A M]
variable {N : Type x} [AddCommGroup N] [Module A N] [Module.Finite A N]

end Ideal.AssociatedGraded.Cokernel

-- Canonical construction and its degreewise action.

