/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Limit.Cohomology
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X : Scheme.{u}}

/- Lemma 36.3.2 (1): if the transition maps on every cohomology sheaf of a sequential inverse
system in `D_QCoh(𝒪_X)` are epimorphisms, then the cohomology sheaf of a derived limit is
isomorphic to the inverse limit of the cohomology sheaves. -/

/- Lemma 36.3.2 (2): under the same degreewise epimorphism hypothesis, the ordinary inverse
limit of the degree-`q` cohomology sheaves, placed in degree zero, is a homotopy limit of their
sequential inverse system. -/

/- Lemma 36.3.2 (3): under the same hypotheses, the inverse limit of the degree-`q` cohomology
sheaves has vanishing positive cohomology on every affine open. -/

end AlgebraicGeometry.Scheme.DerivedQCoh

end
