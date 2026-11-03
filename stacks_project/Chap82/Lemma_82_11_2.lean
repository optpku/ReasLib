/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.FlatPullback.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiniteLocallyFree.RelativeDimension
import StacksCheckRecall

/-!
# Finite locally free morphisms of algebraic spaces and cycles

In Situation 82.2.1, a finite locally free morphism of degree `d` between good
algebraic spaces over `B` is proper and flat of relative dimension `0`, and
push-pull of `k`-cycles is multiplication by `d`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

section

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/- A finite locally free morphism of algebraic spaces is proper. -/

/- A finite locally free morphism of algebraic spaces is flat. -/

end

/- Lemma 82.11.2 (1): In Situation 82.2.1 let `X`, `Y / B` be good. Let
`f : X ⟶ Y` be a finite locally free morphism of degree `d`. Then `f` is of
relative dimension `0`. -/

/- Lemma 82.11.2 (2): In Situation 82.2.1 let `X`, `Y / B` be good. Let
`f : X ⟶ Y` be a finite locally free morphism of degree `d`. Then
`f_* (f^* α) = d • α` for every `α ∈ Z_k(Y)`. -/

