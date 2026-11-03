/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealQuotient

/-!
# Module sheaves along closed immersions

Pushforward along a closed immersion is exact, its adjunction counit is
invertible, and the adjunction unit identifies a module modulo the defining
ideal action with its pullback followed by pushforward.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S}

namespace Modules

end Modules

end AlgebraicGeometry.AlgebraicSpace
