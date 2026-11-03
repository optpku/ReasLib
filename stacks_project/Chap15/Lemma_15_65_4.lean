/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Module
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.65.4

The module-level pseudo-coherence criteria in terms of finiteness, finite presentation, and
finite-free resolutions are owned by `ModuleCat.IsMPseudoCoherent` and
`ModuleCat.IsPseudoCoherent`.

@stack 064T
-/

/- Lemma 15.65.4 (1): `0`-pseudo-coherent modules are exactly finite modules. -/

/- Lemma 15.65.4 (2): `(-1)`-pseudo-coherent modules are exactly finitely presented modules. -/

/- Lemma 15.65.4 (3): a `(-d)`-pseudo-coherence bound is characterized by a finite-free
resolution of length `d`. -/

/- Lemma 15.65.4 (4): pseudo-coherence is characterized by an infinite finite-free
resolution. -/

end
