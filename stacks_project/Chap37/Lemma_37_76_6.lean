/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting.MaximumLocus
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 37.76.6: for a separated locally quasi-finite morphism with a positive
weighting whose fibre integral attains its maximum `d`, the restriction over the
open equality locus is finite. -/

