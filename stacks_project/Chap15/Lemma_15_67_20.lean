/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
import StacksCheckRecall

@[expose] public section

/-!
@stack 0H75

Lemma 15.67.20 is recalled from the explicit ring-homomorphism criterion for Tor-amplitude across
a surjective nilpotent thickening.  Derived extension of scalars is the canonical formalization of
the source's derived tensor base change.
-/

open CategoryTheory

universe u

/- Lemma 15.67.20 (0H75): Tor-amplitude in `[a,b]` is invariant under derived extension along a
surjective ring homomorphism with nilpotent kernel. -/

/- The same nilpotent-thickening criterion for finite Tor dimension. -/

