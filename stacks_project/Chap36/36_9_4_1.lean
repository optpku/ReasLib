/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
open KoszulComplex.PowerTower

universe u

/- 36.9.4.1: For the powered Koszul ideal system `Iₑ` determined by `f`, the
canonical restriction maps `Hom(Iₑ, E) ⟶ H⁰(U, E)` induce
`colimₑ Hom(Iₑ, E) ⟶ H⁰(U, E)`, where `X = Spec(A)` and
`U = AlgebraicGeometry.Scheme.PrincipalOpenCech.openSubset f`. -/

