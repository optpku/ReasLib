/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Lambda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Lambda

/-!
# Cardinal bounds for schemes and algebraic spaces

Typed checks expose the residue-field cardinal invariants and their specifications.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry.Scheme

#check (AlgebraicGeometry.Scheme.lambda :
  ∀ (T : Scheme.{u}),
    Cardinal.{u})

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.lambda :
  ∀ {S : Scheme.{u}} (X : AlgebraicSpace S),
    Cardinal.{u})

end AlgebraicGeometry.AlgebraicSpace
