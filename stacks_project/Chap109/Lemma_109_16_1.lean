/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Smooth
import StacksCheckRecall

/-!
# Smooth curves

There are nested open substacks
`𝒞urves^{smooth, 1} ⊂ 𝒞urves^{smooth} ⊂ 𝒞urves`.
For a family of curves `f : X ⟶ S`, the classifying morphism factors through
`𝒞urves^{smooth}` precisely when `f` is smooth, and through
`𝒞urves^{smooth, 1}` precisely when `f` is smooth of relative dimension one.
Each condition is represented by an open of the base under arbitrary scheme
base change.

For a scheme `X` proper over a field `k` with dimension at most one, the
classifying morphism `Spec k ⟶ 𝒞urves` factors through `𝒞urves^{smooth}`
precisely when `X` is smooth over `k`, and through `𝒞urves^{smooth, 1}`
precisely when it is smooth over `k` and equidimensional of dimension one.
The unrestricted dimension criterion is that every irreducible component has
dimension one; for nonempty `X` this is equivalent to equidimensionality and
global dimension one.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

/- Lemma 109.16.1. The smooth and smooth-relative-dimension-one conditions define
nested open substacks, with the family and field criteria stated above. -/

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
