/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.EtaleChart
import StacksCheckRecall

/-!
# Well-definedness of the Krull dimension of local rings of algebraic spaces

The condition that an étale scheme chart through a point of an algebraic space has stalk of
Krull dimension `d` is independent of the choice of chart, and recovers the usual stalk
dimension when the algebraic space is a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.10.1 (1): let `S` be a scheme, let `X` be an algebraic space over `S`, let `x` be
a point of `X`, and let `d : WithBot ℕ∞`. Then some étale scheme chart through `x` has stalk of
Krull dimension `d` if and only if every étale scheme chart through `x` has stalk of Krull
dimension `d`. -/

/- Lemma 66.10.1 (2): if `X` is representable by a scheme `T` over `S`, then the local ring of
`X` at the image of `t` has Krull dimension `d` if and only if
`ringKrullDim (T.left.presheaf.stalk t) = d`. -/

/- The Krull dimension of the stalk of an étale scheme chart through a common point of an
algebraic space is independent of the choice of chart. -/

/- The value `d` such that the local ring of `X` at `x` has Krull dimension `d` is unique. -/

end AlgebraicGeometry.AlgebraicSpace
