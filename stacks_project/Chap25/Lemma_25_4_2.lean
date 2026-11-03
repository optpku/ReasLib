/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Map
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

namespace CategoryTheory

/- Lemma 25.4.2 [stacks 01GC], positive-degree clause. -/

/- Lemma 25.4.2 [stacks 01GC], degree-zero augmentation clause. -/

#check SimplicialPresheaf.Homology.augmentationMap
#check SimplicialObject.Augmented.zeroMap

#check SimplicialObject.matchingMap

end CategoryTheory
