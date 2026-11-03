/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.BaseChange.Homology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 37.13.15: for a cartesian square of schemes with `g : Y' ⟶ Y` flat,
the canonical map `(g')^* NL(f) ⟶ NL(f')` is a quasi-isomorphism. -/

