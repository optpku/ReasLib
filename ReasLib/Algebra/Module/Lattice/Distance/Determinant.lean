/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Lattice.Distance.Properties

/-!
# Determinants and lattice distance

@stack 02MI

This leaf compares the additive distance between a lattice and its image under a linear
automorphism with the order of vanishing of the determinant.
-/

@[expose] public section

universe u v w

namespace Submodule

variable {R : Type u} {K : Type v} {V : Type w}
variable [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
variable [FiniteDimensional K V] [Ring.KrullDimLE 1 R]

end Submodule
