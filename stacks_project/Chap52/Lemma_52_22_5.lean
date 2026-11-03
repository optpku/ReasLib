/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Situation_52_16_1
public import stacks_project.Chap52.Definition_52_16_5
public import stacks_project.Chap52.Lemma_52_16_11
public import stacks_project.Chap52.Lemma_52_16_3_Instances
public import stacks_project.Chap52.Definition_52_19_1_Completion
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.DimensionGap
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.LocallyFreeStalk
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open TopologicalSpace
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/- Lemma 52.22.5 (1): under Situation 52.16.1, local dualizing,
equidimensional, Cohen-Macaulay, dimension-gap, generation, and completed-stalk
hypotheses, the coherent formal module extends to `S.X`. -/

/- Lemma 52.22.5 (2): under the same hypotheses as (1), if `A` is `S.I`-adically
complete, then the coherent formal module is the completion of a coherent module. -/

/- Lemma 52.22.5 (3): finite local freeness of every stage implies finite local
freeness of each completed stalk away from the vanishing locus of the completed ideal. -/

end AlgebraicGeometry.Scheme.CoherentFormalModules
