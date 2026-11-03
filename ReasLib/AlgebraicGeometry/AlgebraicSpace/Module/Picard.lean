/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Picard
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal

/-!
# Picard groups of algebraic spaces

The Picard group of an algebraic space is the group of isomorphism classes of
tensor-invertible modules on the small étale ringed site. This is the
algebraic-space specialization of `MonoidalCategory.PicardGroup`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace Modules

end Modules

namespace PicardGroup

end PicardGroup

end AlgebraicGeometry.AlgebraicSpace
