/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Cap.Pushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 62.11.6: Proper pushforward commutes with the action of a family of
fibre cycles after base change along a cartesian square. -/

/- The coefficientwise evaluation of the shared-owner compatibility theorem. -/
-- Lemma 62.11.6 (coefficient consequence)

