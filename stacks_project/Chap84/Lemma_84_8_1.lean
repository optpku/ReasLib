/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.EtaleComparison
import StacksCheckRecall

/-!
# Lemma 84.8.1

The canonical comparison units identify the ph inverse image of a small étale
sheaf with its small-to-big inverse image and recover the original sheaf.
Positive higher direct images vanish for locally torsion abelian sheaves.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open AlgebraicGeometry.AlgebraicSpace.PhComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open scoped MorphismOfTopoiIn

universe u

/- Lemma 84.8.1 (1a): the ε comparison unit identifies ε_*a⁻¹F with π⁻¹F. -/

/- Lemma 84.8.1 (1b): the composite comparison unit identifies a_*a⁻¹F with F. -/

/- Lemma 84.8.1 (2): positive higher ε-direct images vanish for locally torsion sheaves. -/

end
