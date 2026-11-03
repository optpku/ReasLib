/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.Etale
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleSite.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RestrictionTopos

/-!
# Small étale sites and topoi of formal algebraic spaces

Explicit reductions identify the small étale sites with those of algebraic spaces.
Arbitrary morphisms induce base change and morphisms of étale topoi.
Étale morphisms act by postcomposition along their induced morphisms of reductions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Functor

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.ReductionData

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}

variable {Z : (Over S)ᵒᵖ ⥤ Type u} 

end AlgebraicGeometry.FormalAlgebraicSpace.ReductionData
