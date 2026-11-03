/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Zero.Localization.Multiplicity
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped BigOperators

universe u v

/- Lemma 42.68.44: for a finite module endomorphism over a Noetherian local ring whose kernel
and cokernel have finite length and whose support has dimension at most one, the cokernel length
minus the kernel length is the sum of the orders of its localized determinant units at the
enumerated nonclosed support primes. -/

