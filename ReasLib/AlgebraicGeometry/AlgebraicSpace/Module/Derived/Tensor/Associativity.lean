/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor.Bifunctor

/-! # Associativity of derived tensor products of étale modules -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.DerivedCategory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Modules.CellTensor

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

end Modules.CellTensor

namespace ModuleDerived

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end ModuleDerived

end AlgebraicGeometry.AlgebraicSpace
