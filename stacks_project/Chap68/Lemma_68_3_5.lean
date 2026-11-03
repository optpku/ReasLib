/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiberDegree.Descent
import StacksCheckRecall

/-!
# Cancellation of universally bounded fibres along flat surjective precomposition

Universally bounded fibres of a morphism from a scheme to an algebraic space
descend along precomposition by a flat surjective morphism of schemes over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.3.5: Let `S` be a scheme. Let `X` be an algebraic space over `S`.
Consider a commutative triangle of morphisms of schemes `U`, `V` to `X`, with
`f : U ⟶ V` over `S` and `h : ofOver V ⟶ X`, so that `g = ofOverMap f ≫ h`.
If `g` has universally bounded fibres and `f` is flat and surjective, then `h`
has universally bounded fibres. -/

/- A fixed numerical bound on fibre degrees of `ofOverMap f ≫ h` also bounds
the fibre degrees of `h`, when `f.left` is flat and surjective. -/

end AlgebraicGeometry.AlgebraicSpace
