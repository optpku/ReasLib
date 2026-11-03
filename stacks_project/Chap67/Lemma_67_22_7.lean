/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt.RepresentedBy
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 67.22.7 (1): if `P` is étale local on source-and-target for scheme
morphisms, then the associated germ-morphism property `representedBy P` is
étale local on source-and-target. -/

namespace AlgebraicGeometry.AlgebraicSpace

open Scheme.Germ.MorphismProperty

/- Lemma 67.22.7 (2): let `P` be étale local on source-and-target for scheme
morphisms, and let `Q` be the associated germ-morphism property
`representedBy P`. For a morphism `f : X ⟶ Y` of algebraic spaces and a
point `x` of `|X|`, `f` has `Q` at `x` if and only if there is an open
neighbourhood `X' ⊂ X` of `x` such that `X' ⟶ Y` has `etaleLocal P`. -/

/- Lemma 67.22.7 (3): let `P` be étale local on source-and-target for scheme
morphisms, and let `Q` be the associated germ-morphism property
`representedBy P`. A morphism `f : X ⟶ Y` of algebraic spaces has
`etaleLocal P` if and only if `f` has `Q` at every point of `|X|`. -/

end AlgebraicGeometry.AlgebraicSpace
