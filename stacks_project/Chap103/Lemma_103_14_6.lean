/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap96.Lemma_96_12_4_LQCoh
public import stacks_project.Chap103.Definition_103_7_1_FlatBaseChange
public import stacks_project.Chap103.Definition_103_9_1_Parasitic
public import stacks_project.Chap103.Lemma_103_14_2_Ringed
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Parasitic
import StacksCheckRecall

/-!
# Parasitic modules via lisse-étale and flat-fppf pullback

On an algebraic stack, parasitic vanishing of an étale module with the flat
base change property is equivalent to vanishing after pullback along the
lisse-étale ringed morphism of Lemma 103.14.2, and parasitic vanishing of an
fppf module is equivalent to vanishing after pullback along the flat-fppf
ringed morphism. The explicit existence premises express a bounded-site size
convention.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack AlgebraicGeometry.GroupoidsOver
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/- Lemma 103.14.6 (1): parasitic vanishing is equivalent to zero
lisseEtale module pullback, under the bounded-site existence premises. -/

/- Lemma 103.14.6 (2): parasitic vanishing is equivalent to zero
flatFppf module pullback, under the bounded-site existence premises. -/

end AlgebraicGeometry.AlgebraicStack
