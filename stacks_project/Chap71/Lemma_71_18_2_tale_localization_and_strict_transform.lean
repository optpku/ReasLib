/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StrictTransform.Etale
import StacksCheckRecall

/-!
# Étale localization and strict transform

Blowups and strict transforms of spaces and quasi-coherent modules commute
with étale scheme localization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 71.18.2 (Étale localization and strict transform)
Étale localization of blowups and the two induced comparison morphisms. -/

