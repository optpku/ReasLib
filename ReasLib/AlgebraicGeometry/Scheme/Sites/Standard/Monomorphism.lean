/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.LowerShriek
public import ReasLib.CategoryTheory.Comma.Over.Mono
public import ReasLib.CategoryTheory.Sites.FullyFaithful

/-!
# Monomorphisms and fully faithful functors of sites

This module re-exports lower shriek for additive sheaves and module sheaves on
standard big sites. It also brings together uniqueness of arrows into a
monomorphism in a slice category and the sheaf adjunctions associated to fully
faithful functors that are both continuous and cocontinuous.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big
