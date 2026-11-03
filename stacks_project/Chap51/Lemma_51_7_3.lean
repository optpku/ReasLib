/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.LocalCohomology.Annihilator
import StacksCheckRecall

universe u

/- Lemma 51.7.3: for finitely generated ideals `J ≤ I`, if a power of `J` annihilates
the degree-`i` local cohomology of `A` supported on `V(I)`, then a power of `J`
annihilates that of every finitely presented `A`-module which is finite locally free
after localization at each `f ∈ I`. -/

