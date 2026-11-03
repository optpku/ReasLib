/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TorAmplitude.Henselization
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DerivedTensorWithAlgebra

universe u

/- Lemma 38.2.6 (1): Tor amplitude over the scheme stalk, a compatible henselization, and
the strict henselization are equivalent. -/

/- Lemma 38.2.6 (2): under derived base change from the henselization, Tor amplitude of the
henselization object joins the three equivalent conditions for the strict-henselization object. -/

/- Lemma 38.2.6 (3): under successive derived base changes from the stalk, Tor amplitude of
the stalk object joins the five equivalent conditions for the two base-changed objects. -/

