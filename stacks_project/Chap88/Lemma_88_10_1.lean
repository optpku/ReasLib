/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigEtale.Algebraization
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 88.10.1: Let `A` be a Noetherian ring and `I = (a)` a principal
ideal. Let `B` be an object of (88.2.0.2) which is rig-étale over `(A, I)`.
Then there exists a finite type `A`-algebra `C` and an `A`-algebra
isomorphism `B ≃ₐ[A] C^∧`. -/

