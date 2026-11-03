/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.FrobeniusTorsion
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v w

/- Lemma 51.18.2: over a regular local ring `A` of prime characteristic `p`, an
`IsLocalRing.maximalIdeal A`-power torsion module invariant under scalar extension
along Frobenius is isomorphic to a direct sum of copies of an injective hull of the
residue field. -/

