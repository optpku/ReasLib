/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.LinearSystem.UniversalDivisor
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearSystem.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Approximation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Bertini theorems for general linear-system sections

This file records the structure morphism of divisors cut out by scalar-extended vectors,
together with Bertini theorems for their smoothness and geometric irreducibility.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

namespace AlgebraicGeometry.LinearSystem

variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k V] {r : ℕ}

end AlgebraicGeometry.LinearSystem
