/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.BaseChange.Derived
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 37.13.16 (1): for a cartesian square of schemes with `f` flat, the canonical
map from the ordinary pullback of `NL(f)` to `NL(f')` is a quasi-isomorphism. -/

/- Lemma 37.13.16 (2): if moreover `NL(f)` has Tor-amplitude in `[-1, 0]`, the canonical
map from its derived pullback to `NL(f')` is an isomorphism in the derived category. -/

