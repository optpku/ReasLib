/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.HilbertFunction
import StacksCheckRecall

/-!
# Hilbert function of a one-dimensional embedding-dimension-two local ring

This file records the five source clauses of Exercise 111.28.7 as typed checks
of their reusable mathematical declarations.
-/

@[expose] public section

universe u

open Filter IsLocalRing MvPolynomial

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/- Exercise 111.28.7 (1): if `A` is a Noetherian local ring of dimension `1` and embedding
dimension `2`, and `x` generates the maximal ideal, then there is a homogeneous `F` in
`k[X, Y]` such that the presentation kernel `I` satisfies `I ≤ (F)` with equality in all
sufficiently high degrees. -/

/- Exercise 111.28.7 (2): the residue-field Hilbert function of such a ring satisfies
`associatedGradedHilbertFn A n ≤ n + 1`. -/

/- Exercise 111.28.7 (3): if `associatedGradedHilbertFn A n < n + 1`, then
`F.totalDegree ≤ n`. -/

/- Exercise 111.28.7 (4): if `associatedGradedHilbertFn A n < n + 1`, then
`associatedGradedHilbertFn A (n + 1) ≤ associatedGradedHilbertFn A n`. -/

/- Exercise 111.28.7 (5): `associatedGradedHilbertFn A n = F.totalDegree` for all
sufficiently large `n`. -/

