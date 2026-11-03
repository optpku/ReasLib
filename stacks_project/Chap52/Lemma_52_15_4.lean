/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.AssociatedPrimeCompletion
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped ENat

noncomputable section

universe u

/- Lemma 52.15.4: for nested ideals `I ≤ 𝔞` in a Noetherian ring `A`, if `A` is
`I`-adically complete, has a dualizing complex, and satisfies the stated dimension
and depth bounds in the two associated-subset cases, completion on
`U = Spec(A) ∖ V(𝔞)` is fully faithful on finite locally free coherent modules. -/

