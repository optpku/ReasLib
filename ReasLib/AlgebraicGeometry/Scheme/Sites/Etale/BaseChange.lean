/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.CategoryTheory.Sites.Over.BaseChange

/-!
# Base change for étale topoi

Cartesian squares of schemes induce the mixed small-to-big base-change identification for
étale direct and inverse images.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

variable {S S' T T' : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.SmallToBig

namespace AlgebraicGeometry.Scheme

variable {X Y V : Scheme.{u}}

end AlgebraicGeometry.Scheme
