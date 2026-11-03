/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSmoothLocal.Locality
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSpace

/- Lemma 74.21.4: if a morphism property `P` of algebraic spaces over a scheme `S`
is étale local on the source, smooth local on the target, and stable under
postcomposition with open immersions, then `P` is étale-smooth local on the
source-and-target. -/

