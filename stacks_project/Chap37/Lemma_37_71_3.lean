/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative.Jacobson
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 37.71.3: a pseudo-coherent derived module for a proper, flat,
finitely presented morphism to `Spec R` is perfect over `Spec R` if its derived
pullback to `Spec (R ⧸ I)` is perfect and `I ≤ Ring.jacobson R`. -/

