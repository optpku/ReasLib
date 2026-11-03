/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.Jacobson
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 110.21.1: there exists a Jacobson, universally catenary, Noetherian domain `B`
with maximal ideals `m1`, `m2` such that `ringKrullDim (Localization.AtPrime m1) = 1` and
`ringKrullDim (Localization.AtPrime m2) = 2`. -/

