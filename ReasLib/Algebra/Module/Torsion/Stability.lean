/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Stability of principal torsion

This leaf owns the module-theoretic condition that the kernel of scalar
multiplication by `a` is unchanged after replacing `a` by `a ^ 2`, together
with the quotient measuring its failure and the annihilator of that quotient.  It also owns the
fixed-cutoff condition that all positive-power torsion has appeared by a specified exponent.

@stack 091X
-/

universe u v

namespace Submodule

variable (R : Type u) (M : Type v)
variable [CommRing R] [AddCommGroup M] [Module R M]

/-- The quotient `M[a ^ 2] / M[a]` measuring the failure of principal
torsion to stabilize after one squaring. -/
@[stacks 07CR "principal torsion step"]
abbrev TorsionStep (a : R) : Type v :=
  torsionBy R M (a ^ 2) ⧸
    (torsionBy R M a).comap (torsionBy R M (a ^ 2)).subtype

namespace TorsionStep

end TorsionStep

end Submodule

namespace Module

variable (R : Type u) (M : Type v)
variable [CommRing R] [AddCommGroup M] [Module R M]

/-- Principal torsion by `a` is stable when the `a`-torsion and
`a ^ 2`-torsion submodules agree. -/
@[stacks 07CR "principal torsion stability"]
def IsTorsionStable (a : R) : Prop :=
  Submodule.torsionBy R M a = Submodule.torsionBy R M (a ^ 2)

/-- All `a`-power torsion is bounded by exponent `c`. -/
@[stacks 091X "bounded principal power torsion at a cutoff"]
def IsPowerTorsionStableAt (a : R) (c : ℕ) : Prop :=
  Submodule.torsion' R M (Submonoid.powers a) =
    Submodule.torsionBy R M (a ^ c)

/-- The annihilator of the quotient measuring the failure of principal
torsion stability. -/
@[stacks 07CR "principal torsion-step annihilator"]
def torsionStepAnnihilator (a : R) : Ideal R :=
  Module.annihilator R (Submodule.TorsionStep R M a)

end Module
