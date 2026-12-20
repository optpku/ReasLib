/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.CoproductRefinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Proetale.Family
public import ReasLib.RingTheory.Etale.WContractible
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# W-contractible schemes and finite coproduct refinements

Pro-étale finite coproduct Zariski refinements characterize
w-contractibility for affine schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.Proetale

/-- A scheme `T` has the finite coproduct Zariski refinement property if every
pro-étale cover of `T` admits a finite coproduct Zariski refinement. -/
def HasFiniteCoproductZariskiRefinement (T : Scheme.{u}) : Prop :=
  ∀ 𝒰 : T.Cover.{u} Scheme.proetalePrecoverage, 𝒰.HasFiniteCoproductZariskiRefinement

end AlgebraicGeometry.Scheme.Proetale

namespace IsWContractibleRing

end IsWContractibleRing
