/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.SurjectiveSquare
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyNoetherianTarget.Counterexample
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NoetherianAtSpecializations.Counterexample

/-!
# Surjective étale squares and Noetherian counterexample constructions

This module re-exports the predicate for invariance of a morphism property between
the horizontal arrows of a commutative square with surjective étale vertical arrows.
It brings this together with the counterexample modules for locally Noetherian targets
and Noetherianity at specializations. The latter supplies a coordinate ring over
`ℂ` in which the product of any two distinct variables vanishes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace LocallyNoetherianTarget

end LocallyNoetherianTarget

namespace NoetherianAtSpecializations

end NoetherianAtSpecializations

end AlgebraicGeometry
