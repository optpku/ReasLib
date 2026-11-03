/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Extension
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/- Exercise 111.38.4: for a field `k` and a projective scheme `X` over `k`, every morphism
`φ : Spec (ProjectiveLine.scheme k).functionField ⟶ X` over `k` factors as the canonical
generic-point morphism
`(ProjectiveLine.scheme k).fromSpecStalk (genericPoint (ProjectiveLine.scheme k))`
followed by a morphism `ψ : ProjectiveLine.scheme k ⟶ X` over `k`. Here
`(ProjectiveLine.scheme k).functionField` is the function field `K` of `𝐏¹_k`, and the
displayed `Spec(k(t)) ⟶ 𝐏¹_k` is `fromSpecStalk` at the generic point. -/

end AlgebraicGeometry
