/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations

/-!
# Small-to-big étale relocalization

This leaf owns the reusable site and sheaf API for the functor which sends an
étale scheme over `T` to the same scheme over `S` along `f : T ⟶ S`.
It exposes both objectwise computations and the adjunction and exactness
interfaces of the construction.
Cross-layer comparisons with big étale morphisms live in the narrower
`Sites/Etale/SmallToBig` leaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme
namespace Etale
namespace SmallToBig

variable {S T : Scheme.{u}}

/-- The relocalization functor from the small étale site of `T` to the big
étale slice site over `S`. -/
abbrev relocalizationFunctor (f : T ⟶ S) : T.Etale ⥤ Over S :=
  MorphismProperty.Over.forget @Etale ⊤ T ⋙ Over.map f

section Identity

variable (S : Scheme.{u})

end Identity

end SmallToBig
end Etale
end AlgebraicGeometry.Scheme
