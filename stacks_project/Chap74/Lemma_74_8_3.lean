/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Smooth.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Descent
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 74.8.3 (1): in a commutative triangle `f ≫ q = p` of algebraic spaces
over `S`, syntomicity descends from `p` to `q` along a surjective syntomic
morphism `f`. -/

/- Lemma 74.8.3 (2): in a commutative triangle `f ≫ q = p` of algebraic spaces
over `S`, smoothness descends from `p` to `q` along a surjective smooth
morphism `f`. -/

/- Lemma 74.8.3 (3): in a commutative triangle `f ≫ q = p` of algebraic spaces
over `S`, étaleness descends from `p` to `q` along a surjective étale morphism
`f`. -/

