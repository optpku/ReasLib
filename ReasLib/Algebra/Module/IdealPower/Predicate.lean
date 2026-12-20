/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.Data.PNat.Basic
public import ReasLib.Algebra.Module.IdealPower.Torsion
public import ReasLib.Algebra.Module.IdealPower.Submodule
public import ReasLib.RingTheory.Ideal.Principal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Modules supported on powers of an ideal

The finite stages are owned by `Ideal.powerAnnihilatedSubmodule` in the sibling
torsion leaf.  The union of those stages is Mathlib's `Ideal.primaryComponent`;
this file only packages the corresponding module predicate and its small,
reusable closure and principal-element bridges.

The fixed-power and unbounded-power submodules are exposed through explicit declarations rather
than competing notation.
-/

@[expose] public section

noncomputable section

universe u v w z

namespace Ideal

variable {R : Type u} [CommSemiring R]

/-- The finite `I`-power-torsion stage, named through the canonical
`Ideal.powerAnnihilatedSubmodule` construction. -/
@[stacks 05E6 "finite ideal-power torsion stage"]
abbrev powerTorsion (I : Ideal R) (M : Type v) [AddCommMonoid M] [Module R M] (n : ℕ) :
    Submodule R M :=
  I.powerAnnihilatedSubmodule M n

end Ideal

namespace Module

open scoped DirectSum

section CommSemiring

variable {R : Type u} [CommSemiring R]

/-- A module is annihilated by a power of `I` when one exponent works uniformly for all
elements. -/
@[stacks 0927 "module annihilated by an ideal power"]
def IsAnnihilatedByPower
    (I : Ideal R) (M : Type v) [AddCommMonoid M] [Module R M] : Prop :=
  ∃ n : ℕ, I ^ n ≤ Module.annihilator R M

variable {M : Type v} [AddCommMonoid M] [Module R M]

-- Proof strategy: unfold the annihilator and `Ideal.PowerSubmodule.stage`, then compare
-- membership elementwise using `Submodule.eq_bot_iff`.

-- Proof strategy: unfold `IsAnnihilatedByPower` and apply
-- `pow_le_annihilator_iff_stage_eq_bot` under the existential quantifier.

end CommSemiring

section CommRing

variable {R : Type u} [CommRing R]

/-- A module is power torsion for an ideal when its canonical primary component is the whole
module.

The primary-component formulation is the canonical owner; the elementwise
positive-exponent formulation is exposed by `isIdealPowerTorsion_iff` below. -/
@[stacks 05E6 "Definition 15.89.1 (1), ideal-power torsion module"]
abbrev IsIdealPowerTorsion (I : Ideal R) (M : Type v) [AddCommMonoid M] [Module R M] : Prop :=
  Ideal.primaryComponent M I = ⊤

variable {M : Type v} [AddCommMonoid M] [Module R M]

-- Proof strategy: choose the uniform exponent from `h` and show every element belongs to
-- the corresponding stage of `Ideal.primaryComponent`.

-- Proof strategy: unfold `IsIdealPowerTorsion` and `Ideal.primaryComponent`, then rewrite
-- membership in the supremum of the increasing finite stages.

-- Proof strategy: start from `isIdealPowerTorsion_iff_exists_stage`, translate stage
-- membership with `Submodule.mem_torsionBySet_iff`, and replace a natural witness by a
-- positive one using monotonicity of ideal powers.

-- Proof strategy: use the bounded-torsion criterion with exponent `n`; every element of
-- `I ^ n` acts trivially on the quotient.

-- Proof strategy: apply the elementwise criterion in both directions and transport each
-- annihilation equation through `e` or `e.symm`.

-- Proof strategy: use finite support of a direct-sum element, choose one exponent for each
-- occupied component, and take a common upper bound before applying the elementwise criterion.

-- Proof strategy: ext an element and identify membership in a principal ideal power with
-- annihilation by a sufficiently large power of `f`.

-- Proof strategy: unfold both predicates and rewrite the primary component using
-- `primaryComponent_principalIdeal_eq_fPowerTorsion`.

end CommRing

end Module

end
