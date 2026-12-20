/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations

/-!
# Small-to-big Zariski relocalization

This leaf owns the reusable site and sheaf API for the functor sending an open
scheme over `T` to the same scheme over `S` along `f : T ⟶ S`, together with
its computational, adjunction, and finite-limit interfaces.
Cross-layer comparisons with big Zariski morphisms live in the narrower
`Sites/Zariski/SmallToBig` leaf.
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
namespace Zariski
namespace SmallToBig

variable {S T : Scheme.{u}}

/-- The relocalization functor from the small Zariski site of `T` to the big
Zariski slice site over `S`. -/
abbrev relocalizationFunctor (f : T ⟶ S) : T.smallZariskiSite ⥤ S.bigZariskiSite :=
  MorphismProperty.Over.forget @IsOpenImmersion ⊤ T ⋙ Over.map f

section Identity

variable (S : Scheme.{u})

end Identity

end SmallToBig
end Zariski
end AlgebraicGeometry.Scheme
