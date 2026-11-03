/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.FiniteDescent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/-!
# Lemma 33.38.7 canonical check

Finite descent of invertible modules across a discrete open complement is
owned by the scheme-morphism Picard API.
-/

/- Lemma 33.38.7: for a finite morphism that is an isomorphism over an open
subset with discrete complement, every invertible module on the source is the
pullback of an invertible module on the target. -/

