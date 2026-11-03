/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.ClosedImmersion
import StacksCheckRecall

/-!
# Base change of closed immersions of formal algebraic spaces

A base change of a closed immersion of formal algebraic spaces is again a
closed immersion.
-/

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

universe u

/- Lemma 87.27.3: A base change of a closed immersion is a closed immersion.
This presheaf-level statement applies in particular to formal algebraic spaces. -/

