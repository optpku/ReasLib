/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Lattice
public import Mathlib.RingTheory.LocalRing.Defs
public import ReasLib.Algebra.Module.Lattice.Distance
public import ReasLib.RingTheory.KrullDimension.LocalRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Algebraic properties of lattice distance

The definition lives in `Distance`.  This leaf keeps the algebraic laws and the one-dimensional
lattice additivity criterion separate, so users that only need the invariant do not import the
local-domain hypotheses.
-/

@[expose] public section

universe u v w

namespace Submodule

variable {R : Type u} {V : Type v}
variable [CommRing R] [AddCommGroup V] [Module R V]

end Submodule

namespace Submodule

variable {R : Type u} {K : Type v} {V : Type w}
variable [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

end Submodule

namespace Submodule

variable {R : Type u} {K : Type v} {V : Type w}
variable [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K] [Ring.KrullDimLE 1 R]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

end Submodule
