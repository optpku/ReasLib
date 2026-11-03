/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/-!
# Definition 29.38.1

The reusable relative-very-ampleness owner is maintained in
`ReasLib.AlgebraicGeometry.Scheme.Module.Ample.RelativeVery`.
-/

/- Definition 29.38.1: an invertible module is relatively very ample exactly when it is the
pullback of the tautological module along an immersion into a projective bundle over the base. -/

