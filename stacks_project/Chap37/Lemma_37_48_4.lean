/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Finite.Extension
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 37.48.4: a surjective finite morphism over a quasi-compact open subscheme
extends to a surjective finite morphism over the ambient scheme whose pullback is
isomorphic to the original morphism over the open subscheme. -/

