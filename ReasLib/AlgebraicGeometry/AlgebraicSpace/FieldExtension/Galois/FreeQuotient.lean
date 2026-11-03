/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldExtension.Galois
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FreeQuotient.Torsor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite Galois base change as a free quotient of algebraic spaces

A finite Galois extension acts freely on the field-extension base change of an
algebraic space, and the canonical projection is a free quotient morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FieldExtension

namespace Galois

end Galois

end AlgebraicGeometry.AlgebraicSpace.FieldExtension
