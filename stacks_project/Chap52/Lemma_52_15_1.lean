/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Lemma_52_15_1_Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentCompletion

variable {X : Scheme.{u}} [IsNoetherian X]

/- Lemma 52.15.1 (1): quasi-affineness and completeness of the structure sheaf imply
eventual completeness of the nonnegative tensor powers of an ample invertible module. -/

/- Lemma 52.15.1 (2): eventual completeness of the nonnegative tensor powers of an ample
invertible module implies completeness of every finite locally free coherent module. -/

/- Lemma 52.15.1 (3): completeness of every finite locally free coherent module implies
full faithfulness of completion on the corresponding full subcategory. -/

/- Lemma 52.15.1 (4): full faithfulness of completion on finite locally free coherent modules
implies completeness of every such module. -/

end AlgebraicGeometry.Scheme.CoherentCompletion
