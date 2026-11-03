/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Scalar.Multiplicity
import StacksCheckRecall

universe u v

/- Lemma 42.3.1: if a finite module `M` over a Noetherian local ring has support dimension
at most one, `M / xM` has support dimension at most zero, and its nonclosed support points are
the distinct primes `q i`, then the multiplicity of `(0, x)` is the sum of the orders of `x`
weighted by the lengths of the localizations of `M`. -/

