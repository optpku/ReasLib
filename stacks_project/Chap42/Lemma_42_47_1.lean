/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap42.Lemma_42_35_3_Vanishing
public import stacks_project.Chap42.Lemma_42_47_1_LocalizedClass
public import stacks_project.Chap42.Situation_42_50_1_LocalizedChern
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/- Lemma 42.47.1 (1): if a perfect complex on the second member of a set-theoretic closed
cover restricts to zero on the intersection, then it has a unique localized Newton
bivariant class characterized on both cover components after every locally finite-type
base change. -/

/- Lemma 42.47.1 (2): if the restriction of a perfect complex on the second member of a
set-theoretic closed cover is a degree-zero vector bundle of pointwise rank less than `p`,
then it has a unique localized Chern bivariant class characterized on both cover components
after every locally finite-type base change. -/

end AlgebraicGeometry.LocalizedChern
