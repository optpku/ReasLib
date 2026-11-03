/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.NeighborhoodCompletion
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry
open localCohomology

/- Lemma 52.15.8

Let `A` be a Noetherian ring, let `f ∈ 𝔞 ⊆ A`, and let `U = Spec(A) ∖ V(𝔞)`.
If `A` is `(f)`-adically complete, `f` is regular, and `H¹_𝔞(A / fA)` is finite
over `A`, then neighborhood completion along `f𝒪_U` is fully faithful on finite
locally free coherent modules. -/

