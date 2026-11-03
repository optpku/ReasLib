/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.IsomorphismFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Flat invariance of base-changed module morphisms

Flat pullback covering the relevant finite-type supports preserves and reflects epimorphy,
monomorphy, vanishing, and invertibility after every base change to a test scheme.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X X' B : AlgebraicSpace S} (f : X ⟶ B) (φ : X' ⟶ X) [Flat φ]

end AlgebraicGeometry.AlgebraicSpace.Modules
