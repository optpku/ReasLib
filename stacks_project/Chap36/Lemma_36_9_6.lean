/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen.Factorization
public import stacks_project.Chap36.Proposition_36_9_5
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open KoszulComplex.PowerTower

universe u

namespace AlgebraicGeometry
namespace RingedSpace
namespace ModuleDerived
namespace Koszul

/- Lemma 36.9.6: let `X = Spec(A)` and let
`U = Scheme.PrincipalOpenCech.openSubset f`. If the restrictions to `U` of the homology
sheaves of `E : Scheme.DerivedQCoh X` vanish in degrees `-r + 1, …, 0`, then every
degree-zero global section `s : affineUnitDerived A ⟶ E.obj` factors through a powered
Koszul object. Here `derivedStage f e` is the source's `K_(e + 1)`, since the tower is
indexed from zero. -/

end Koszul
end ModuleDerived
end RingedSpace
end AlgebraicGeometry

end
