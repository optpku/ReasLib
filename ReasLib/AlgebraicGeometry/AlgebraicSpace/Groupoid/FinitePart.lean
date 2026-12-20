/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.WithSection

/-!
# Finite-part groupoid in algebraic spaces

A groupoid in algebraic spaces over `B` whose source and target are separated and
locally of finite type has a finite-part groupoid `(U', Z_univ, s', t', c', e', i')`
and a canonical morphism to the original groupoid.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- The identity-arrow map of `G` is a section of the source map on underlying
algebraic spaces. -/
theorem unit_source_left (G : GroupoidAlgebraicSpace B) :
    G.e.left ≫ G.s.left = 𝟙 G.U.left := by
  exact congrArg (fun f ↦ f.left) G.identity_source

variable (G : GroupoidAlgebraicSpace B)

variable [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
variable [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left]

end AlgebraicGeometry.GroupoidAlgebraicSpace
