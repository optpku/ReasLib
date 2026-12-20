/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Localization.AtPrime.Relative

/-!
# Prime-Local Criteria for Flat Modules

Local flatness predicates and criteria for modules. Relative prime localizations keep their
induced scalar action inside the predicate, avoiding noncanonical localization instances.
-/

@[expose] public section

universe u v w x

namespace Module

section Absolute

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

/-- Flatness of the localization of an `R`-module at a prime of `R`. -/
@[stacks 00HT "flatness at a prime"]
abbrev Flat.AtPrime (p : PrimeSpectrum R) : Prop :=
  Module.Flat (Localization.AtPrime p.asIdeal) (LocalizedModule.AtPrime p.asIdeal M)

/-- Flatness of the localization of an `R`-module at a maximal ideal of `R`. -/
@[stacks 00HT "flatness at a maximal ideal"]
abbrev Flat.AtMaximal (m : MaximalSpectrum R) : Prop :=
  Module.Flat (Localization.AtPrime m.asIdeal) (LocalizedModule.AtPrime m.asIdeal M)

end Absolute

section Relative

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [CommSemiring A] [Algebra R A]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Flatness of `LocalizedModule.AtPrime q.asIdeal M` over the local base ring
`Localization.AtPrime (q.asIdeal.under R)`.  The induced action is explicit in the definition
rather than registered as a global instance. -/
@[stacks 00HT "relative flatness at a prime"]
noncomputable abbrev Flat.AtPrimeOver (q : PrimeSpectrum A) : Prop :=
  -- Local declaration justification (instance diamond): the relative localized module action is
  -- selected by the named support API and is intentionally not registered globally.
  letI : Module (Localization.AtPrime (q.asIdeal.under R))
      (LocalizedModule.AtPrime q.asIdeal M) :=
    Localization.AtPrime.Relative.algebraMapModule (R := R) (M := M) q.asIdeal
  Module.Flat (Localization.AtPrime (q.asIdeal.under R))
    (LocalizedModule.AtPrime q.asIdeal M)

/-- Flatness of `LocalizedModule.AtPrime m.asIdeal M` over
`Localization.AtPrime (m.asIdeal.under R)` at a maximal ideal of `A`. -/
@[stacks 00HT "relative flatness at a maximal ideal"]
noncomputable abbrev Flat.AtMaximalOver (m : MaximalSpectrum A) : Prop :=
  -- Local declaration justification (instance diamond): use the same noncanonical relative action
  -- for a maximal prime without polluting global typeclass search.
  letI : Module (Localization.AtPrime (m.asIdeal.under R))
      (LocalizedModule.AtPrime m.asIdeal M) :=
    Localization.AtPrime.Relative.algebraMapModule (R := R) (M := M) m.asIdeal
  Module.Flat (Localization.AtPrime (m.asIdeal.under R))
    (LocalizedModule.AtPrime m.asIdeal M)

end Relative

namespace Flat

section Absolute

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Absolute

section Relative

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [CommSemiring A] [Algebra R A]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]

end Relative

end Flat

end Module
