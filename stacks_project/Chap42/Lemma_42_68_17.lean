/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero.Determinant
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R]

/- Lemma 42.68.17 (1): the periodic determinant of `(M, φ, 0)` is the
finite-length determinant of the isomorphism `φ`. -/

/- Lemma 42.68.17 (2): the periodic determinant of `(M, 0, ψ)` is the inverse
of the finite-length determinant of the isomorphism `ψ`. -/

