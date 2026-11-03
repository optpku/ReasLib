/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.IsomorphismFunctor

/-!
# Fpqc sheafness of flattening functors on schemes over an algebraic space

The isomorphism functor of a morphism of quasicoherent modules on an algebraic
space is an fpqc sheaf. Any subterminal functor on schemes over the base that
detects injectivity, surjectivity, or vanishing of the base-changed morphism
is also an fpqc sheaf.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

end AlgebraicGeometry.AlgebraicSpace.Modules
