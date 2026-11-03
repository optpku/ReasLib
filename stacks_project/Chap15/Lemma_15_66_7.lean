/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.IdealPower
import StacksCheckRecall

/-!
Lemma 15.66.7 (0A7D): nonzero homology modulo a maximal ideal is detected by a map to a finite
module annihilated by a power of that ideal.

@stack 0A7D
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

/- Lemma 15.66.7 (0A7D), with the maximal-ideal hypothesis visible as canonical instance data. -/
