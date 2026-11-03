/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.StarIdeal
import StacksCheckRecall

/-!
# Exercise 111.58.4

Irreducible components of `zeroLocus (xy, xz, xw)` in
`Spec(MvPolynomial (Fin 4) k)`, and their topological Krull dimensions.
-/

@[expose] public section

universe u

noncomputable section

open MvPolynomial PrimeSpectrum

/- Exercise 111.58.4 (1): over a field `k`, the irreducible components of the zero locus of
`(X 0 * X 1, X 0 * X 2, X 0 * X 3)` are the hyperplane and axis zero loci. -/

/- Exercise 111.58.4 (2): the hyperplane component has topological Krull dimension `3`. -/

/- Exercise 111.58.4 (3): the axis component has topological Krull dimension `1`. -/

