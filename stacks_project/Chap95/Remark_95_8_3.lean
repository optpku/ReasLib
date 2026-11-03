/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.CardinalType
import StacksCheckRecall

/-!
# Remark 95.8.3

The discussion of the stack of finite type algebraic spaces still produces a
stack over `(Sch/S)_fppf` if one restricts to algebraic spaces `X / U` that are
locally of finite type and whose inverse image of every affine open of `U` is
covered by countably many affines. Independently, a bound `κ` on generators of
ring extensions and on affine covers of inverse images of affines produces a
stack `Spaces_κ` over `(Sch/S)_fppf`, with `Scheme.{u}` large enough for
`κ : Cardinal.{u}`. Both stacks admit essentially surjective full subcategories
whose projections are stacks with `u`-small fibers. The same-universe convention
uses `S : Scheme.{u}`, `κ : Cardinal.{u}`, ring carriers in `Type u`, and
`u`-small atlas indices to express the required size of the scheme universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Remark 95.8.3: the stack over `(Sch/S)_fppf` of algebraic spaces
`X / U` that are locally of finite type and whose inverse image of every affine
open of `U` is covered by countably many affines. -/

end AlgebraicGeometry.AlgebraicSpace
