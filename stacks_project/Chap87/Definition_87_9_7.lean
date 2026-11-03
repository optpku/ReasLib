/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.TypeConditions
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicTypes
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.McQuillan
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry

universe u v

/- Definition 87.9.7 (1): for a scheme `S` and an affine formal algebraic space
`X` over `S`, we say `X` is McQuillan if `X` satisfies the equivalent
conditions of Lemma 87.9.6. -/

/- Definition 87.9.7 (2): writing `A` for the weakly admissible topological ring
associated to `X`, we say `X` is classical if `X` is McQuillan and `A` is
admissible. -/

/- Definition 87.9.7 (3): writing `A` for the weakly admissible topological ring
associated to `X`, we say `X` is weakly adic if `X` is McQuillan and `A` is
weakly adic. -/

/- Definition 87.9.7 (4): writing `A` for the weakly admissible topological ring
associated to `X`, we say `X` is adic if `X` is McQuillan and `A` is adic. -/

/- Definition 87.9.7 (5): writing `A` for the weakly admissible topological ring
associated to `X`, we say `X` is adic* if `X` is McQuillan, `A` is adic, and
`A` has a finitely generated ideal of definition. -/

/- Definition 87.9.7 (6): writing `A` for the weakly admissible topological ring
associated to `X`, we say `X` is Noetherian if `X` is McQuillan and `A` is
both Noetherian and adic. -/

