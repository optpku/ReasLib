/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import Mathlib.CategoryTheory.CatCommSq
public import Mathlib.CategoryTheory.Galois.Action

/-!
# Open subschemes and the étale fundamental group

This module gathers the finite étale fiber functors and induced
fundamental-group maps used for open inclusions, along with the stalkwise
unibranch condition. It also re-exports categorical commutative squares
and the action of fiber-functor automorphisms on fibers.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
universe u w

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
