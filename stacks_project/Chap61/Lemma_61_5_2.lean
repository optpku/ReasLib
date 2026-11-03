/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.VanishingPatternRefinement
import StacksCheckRecall

@[expose] public section

universe u v

open Set Topology

/- Lemma 61.5.2: let `X = Spec(A)`. Given any finite stratification
`X = ⨿ T i` by constructible subsets, there exists a finite subset `E ⊆ A`
such that the vanishing-pattern stratification (61.5.1.2)
`X = ⨿ vanishingStratum E' (E \ E')` as `E' ⊆ E` refines `X = ⨿ T i`. -/

