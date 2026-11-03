/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap66.Lemma_66_8_1
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Topology

universe u

/- Definition 66.8.2: let `S` be a scheme, let `X` be an algebraic space over `S`,
and let `E ⊂ |X|` be a subset. We say `E` is étale locally constructible if the
equivalent conditions of Lemma 66.8.1 are satisfied. If `X` is representable this
is ordinary local constructibility on the scheme. -/

