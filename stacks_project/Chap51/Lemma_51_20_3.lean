/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AdicUniformity
import StacksCheckRecall

universe u

open CategoryTheory

/- Lemma 51.20.3: for every positive `n`, some later ideal-power quotient map
`A ⧸ I ^ m ⟶ A ⧸ I ^ n` induces zero on `Tor` in every degree strictly above
the local-cohomological dimension of `I`. This is condition (6) of Lemma 51.20.2,
and hence is equivalent to its lift and Ext conditions for these finite modules. -/

