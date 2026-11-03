/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.Grading.Quotient
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.Quotient
import StacksCheckRecall

/-!
# Blowing up: Part III

This file records the four clauses of Exercise 111.27.10: surjectivity of the
canonical Rees quotient map, the induced bijection from
`ProjectiveSpectrum (Grading.grade (I.map (Ideal.Quotient.mk p)))` onto the
strict transform of `PrimeSpectrum.zeroLocus p`, the identification of that
strict transform with `ProjectiveSpectrum.zeroLocus` of
`Grading.strictTransformIdeal I p`, and the separation of incomparable prime
loci after blowing up `p + q`.
-/

universe u

open AlgebraicGeometry

/- Exercise 111.27.10 (1): the Rees quotient map is surjective. -/

/- Exercise 111.27.10 (2): the quotient projective spectrum maps bijectively onto
the strict transform of the prime vanishing locus. -/

/- Exercise 111.27.10 (3): the homogeneous kernel has degree-`d` piece
`I ^ d ∩ p` and its zero locus is the strict transform. -/

/- Exercise 111.27.10 (4): blowing up the sum of incomparable prime ideals
separates their strict transforms. -/

