/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Dominant
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory

/- Lemma 35.24.2: the property `P(f)` given by “`f` is dominant” is fppf local on the
base. -/

