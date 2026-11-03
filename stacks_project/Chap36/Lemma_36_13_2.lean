/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Restriction

@[expose] public section

open AlgebraicGeometry CategoryTheory ExactFunctor.Derived.Bounded

universe u w

/- Lemma 36.13.2: bounded derived restriction of coherent modules along an open immersion
into a Noetherian scheme is essentially surjective. -/

