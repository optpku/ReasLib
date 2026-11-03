/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing

/-!
# Commutative structure sheaves for associated modules

This source bridge checks the reusable commutative-ring-valued associated-module API.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme

variable {C : Type w} [Category.{v} C] {S : Scheme.{u}}

namespace AssociatedModule

end AssociatedModule

end AlgebraicGeometry.Scheme
