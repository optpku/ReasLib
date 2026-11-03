/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Hom.Multiplicity
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u v

/- Lemma 42.2.5: a morphism of `(2, 1)`-periodic complexes whose source and target
cohomology modules, underlying kernel, and underlying cokernel have finite length preserves
multiplicity. -/

