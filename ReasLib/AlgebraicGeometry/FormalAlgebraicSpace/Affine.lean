/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic

/-!
# Affine formal algebraic spaces

An affine formal algebraic space over `S` is a directed affine thickening
colimit of schemes over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- A functor of points on schemes over `S` is an affine formal algebraic space
when it is a directed affine thickening colimit. -/
class IsAffine {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) : Prop where
  /-- There is a directed diagram of affine thickenings whose Yoneda colimit is
  isomorphic to `X`. -/
  exists_diagram :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (D : Λ ⥤ Over S),
      IsDirectedAffineThickeningColimit D X

namespace IsAffine

end IsAffine

end AlgebraicGeometry.FormalAlgebraicSpace
