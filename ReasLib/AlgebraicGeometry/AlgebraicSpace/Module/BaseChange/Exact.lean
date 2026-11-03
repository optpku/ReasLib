/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Exact sequences under base change of modules on algebraic spaces

In a right exact sequence of quasi-coherent modules, the second morphism becomes an
isomorphism after base change precisely when the first morphism becomes zero.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

end AlgebraicGeometry.AlgebraicSpace.Modules
