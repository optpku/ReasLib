/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteLength
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 47.16.4: For a normalized dualizing complex `ω` over a Noetherian local ring `A` and
an injective hull `E` of its residue field, derived internal Hom into `ω` on finite-length
`A`-modules is naturally isomorphic to ordinary dualization into `E`, concentrated in degree
zero. -/

