/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.RingTheory.RingHom.Fiber.FiniteType
import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.RelativeDualizing

@[expose] public section

open CategoryTheory

noncomputable section

universe u

/- Lemma 47.25.5: for a flat finite-type algebra of Noetherian rings, all residue-field
fibres are Gorenstein if and only if its presentation-defined relative dualizing complex
is tensor-invertible in `D(A)`. -/

