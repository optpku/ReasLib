/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.IdealPower.TorsionIdeal
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module

/-!
# Kollár's exceptional finite-extension alternative

This leaf owns the reusable predicates behind the fourth alternative in
Kollár's local-ring dichotomy.  The existential owner is separated from the
explicit ring-hom view, and the chapter-facing names remain thin bridges in
the source file.
-/

@[expose] public section

universe u

namespace IsLocalRing.Kollar

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- Kollár's exceptional alternative: a nontrivial finite `R`-algebra whose canonical map is not
bijective, whose kernel and cokernel are killed by one power of the maximal ideal, and for which
the maximal ideal is not an associated prime of the target. -/
@[stacks 0BHZ "Kollár exceptional finite extension"]
def HasExceptionalExtension : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.Finite R S) (_ : Nontrivial S),
    ¬ Function.Bijective (algebraMap R S) ∧
      (∃ n : ℕ,
        (maximalIdeal R) ^ n • (RingHom.ker (algebraMap R S) : Submodule R R) = ⊥ ∧
        (maximalIdeal R) ^ n • (⊤ : Submodule R S) ≤ (Algebra.linearMap R S).range) ∧
      maximalIdeal R ∉ associatedPrimes R S

/-- The canonical maximal-ideal power-torsion ideal used in Kollár's construction. -/
@[stacks 0BHZ "maximal-ideal power-torsion ideal"]
abbrev powerTorsionIdeal : Ideal R :=
  Ideal.powerTorsionIdeal (maximalIdeal R)

namespace powerTorsionIdeal

end powerTorsionIdeal

end IsLocalRing.Kollar

namespace RingHom.Kollar

variable {R : Type u} {S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]

/-- A ring map is a Kollár exceptional extension when its induced algebra satisfies the finite,
non-bijective, maximal-ideal-power torsion, and associated-prime conditions. -/
@[stacks 0BHZ "map-level Kollár exceptional extension"]
def IsExceptionalExtension (f : R →+* S) : Prop :=
  let _ : Algebra R S := f.toAlgebra
  Nontrivial S ∧
    Module.Finite R S ∧
      ¬ Function.Bijective f ∧
        (∃ n : ℕ,
          (IsLocalRing.maximalIdeal R) ^ n • (RingHom.ker f : Submodule R R) = ⊥ ∧
            (IsLocalRing.maximalIdeal R) ^ n • (⊤ : Submodule R S) ≤
              (Algebra.linearMap R S).range) ∧
          IsLocalRing.maximalIdeal R ∉ associatedPrimes R S

namespace IsExceptionalExtension

end IsExceptionalExtension

end RingHom.Kollar
