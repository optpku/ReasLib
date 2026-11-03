/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Quasicoherent

/-!
# Associated-module functors on standard scheme sites

This module makes the associated-module constructions functorial in the
quasi-coherent module on the base scheme.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {C : Type w} [Category.{v} C] {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.AssociatedModule

namespace bigFunctor

end bigFunctor

namespace smallFunctor

end smallFunctor

end AlgebraicGeometry.Scheme.AssociatedModule
