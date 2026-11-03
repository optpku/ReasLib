/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Localization.FractionRing.Jacobson
import StacksCheckRecall

/-!
# Lemma 33.37.8

The finite-family Jacobson-radical denominator statement is the direct
`FractionRing.Jacobson.exists_nonzero_with_inv_mem_jacobson` API.
-/

open scoped TensorProduct

universe u v w

/- Lemma 33.37.8: a common nonzero denominator has inverse in every Jacobson radical. -/

