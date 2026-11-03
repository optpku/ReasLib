/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ComplementaryPowers
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

/- Lemma 42.3.3: if `φ ^ n = 0` for `0 < n` and
`ker φ / range (φ ^ (n - 1))` has finite length, then the multiplicity of the
two-periodic complex with differentials `φ ^ i` and `φ ^ (n - i)` is zero for every
`i ≤ n`. -/

