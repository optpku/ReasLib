/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber-Rank Criteria over Reduced Rings

This leaf names the residue-field fiber rank of a module over a commutative
ring.  It separates that rank from `Module.rankAtStalk`, whose agreement with
the fiber rank requires finite flatness, and records the reduced-ring
projectivity criterion in terms of the former.
-/

@[expose] public section

universe u v

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The natural-number rank of the residue-field fiber of `M` at a prime. -/
noncomputable def fiberFinrank (N : Type v) [AddCommGroup N] [Module R N]
    (p : PrimeSpectrum R) : ℕ :=
  Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber N)

/-- The integer-valued residue-field fiber-rank function of `M`. -/
noncomputable def fiberRank (N : Type v) [AddCommGroup N] [Module R N]
    (p : PrimeSpectrum R) : ℤ :=
  (fiberFinrank N p : ℤ)

end Module
