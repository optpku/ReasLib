/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.Family
import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.FullyFaithful

/-!
# Full faithfulness of pullback along fiberwise fpqc refinements

A same-base refinement of fixed-target scheme families induces a fully faithful pullback
functor on descent data when every fiber is an fpqc covering family.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme.DescentData.Pullback

variable {S : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S}
variable {𝒱 : SemiRepresentableFamily.Over.{w} S}

end AlgebraicGeometry.Scheme.DescentData.Pullback
