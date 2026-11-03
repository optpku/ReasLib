/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.Smooth
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.Etale
import StacksCheckRecall

/-!
# Reduction squares of smooth morphisms of formal algebraic spaces

A morphism of formal algebraic spaces representable by algebraic spaces and
smooth has cartesian reduction square, identifying
the reduction of `X` with the fibre product of `X` and the reduction of `Y` over `Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/- Lemma 87.12.3: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
formal algebraic spaces over `S` which is representable by algebraic spaces
and smooth (for example étale). Then the reduction of `X` is the fibre product
of `X` and the reduction of `Y` over `Y`, with its canonical maps. -/

/- The reduction square of an étale morphism is cartesian. -/

end AlgebraicGeometry.FormalAlgebraicSpace
