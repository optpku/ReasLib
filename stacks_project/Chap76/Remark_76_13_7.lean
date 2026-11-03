/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting.EtaleSurjective
import StacksCheckRecall

/-!
# Tempting equivalence for formal smoothness after étale-on-top

In the situation of Lemma 76.13.6 it is tempting to conclude
`FormallySmooth b ↔ FormallySmooth (a ≫ b)`. The forward implication holds;
the converse is not claimed and is likely false. The actual converse content
of the previous lemma is étale affine local lifting, not `FormallySmooth b`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Over

universe u

/- Remark 76.13.7 (1): In the situation of Lemma 76.13.6, if `a : F ⟶ G` is a
representable, surjective, and étale transformation of functors on
`(Sch/S)_fppf` and `b : G ⟶ H` is formally smooth, then `a ≫ b` (source
`b ∘ a`) is formally smooth. This is the true direction of the tempting
equivalence `FormallySmooth b ↔ FormallySmooth (a ≫ b)`. -/

/- Remark 76.13.7 (2): The converse `FormallySmooth (a ≫ b) → FormallySmooth b`
is not claimed and is likely not true in general; there is no
`FormallySmooth.of_precomp`. The actual converse content of Lemma 76.13.6 is
that formal smoothness of `a ≫ b` (source `b ∘ a`) yields étale affine local
lifts against an affine first-order thickening, not global formal smoothness
of `b`. -/

