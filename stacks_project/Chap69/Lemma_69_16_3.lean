/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.AffineVanishingH1
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.CohomologyBaseChange

/-!
# Lemma 69.16.3

Affine morphisms preserve first-cohomology vanishing in Situation 69.16.1.
Spectrum base change has affine projection and the prescribed ring of global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 69.16.3 (1): First cohomology of every quasi-coherent module vanishes
on the domain of an affine morphism in Situation 69.16.1. -/

/- Lemma 69.16.3 (2): The projection from spectrum base change is affine. -/

/- Lemma 69.16.3 (2): The canonical map from the base-change ring to global
sections is invertible in Situation 69.16.1. -/

