/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Chow
import StacksCheckRecall

/-!
# Lemma 42.58.1

On a quasi-compact regular finite-type scheme over `S` with affine diagonal and
bounded relative dimension, Chern character followed by cap against `[X]` is an
isomorphism `K₀(Vect(X)) ⊗ ℚ ≃ CH_*(X) ⊗ ℚ`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 42.58.1: On a quasi-compact regular finite-type scheme over `S` with affine
absolute diagonal and bounded relative dimension, the canonical Chern character followed
by cap against `[X]` is an isomorphism on rational vector-bundle `K₀`. -/

