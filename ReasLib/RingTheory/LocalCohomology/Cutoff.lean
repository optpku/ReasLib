/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Ideal.Localization
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# The depth–dimension cutoff for local cohomology

For an ideal `I` in a Noetherian ring `A` and a finite `A`-module `M`,
the cutoff is the infimum over pairs of primes `p ≤ q` with `I` contained
in `q` and `p` outside `V(I)`. Each pair contributes the depth of
`M` localized at `p` plus the Krull dimension of `A/p` localized at the
image of `q`. The cutoff is top when there are no such pairs.
-/

@[expose] public section

open scoped ENat

universe u v

namespace Module.LocalCohomology

/-- The depth-dimension value associated to two comparable primes of a finite module. -/
noncomputable def pairValue {A : Type u} [CommRing A] [IsNoetherianRing A]
    (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (p q : PrimeSpectrum A) : WithBot ℕ∞ :=
  .some (moduleDepth (Localization.AtPrime p.asIdeal)
    (LocalizedModule.AtPrime p.asIdeal M)) +
      ringKrullDim (p.asIdeal.quotientAtPrime q)

/-- The admissible depth-dimension values for a finite module along prime chains
from outside `V(I)` to inside `V(I)`. -/
noncomputable def values {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Set (WithBot ℕ∞) :=
  {d | ∃ p q : PrimeSpectrum A,
    ¬ I ≤ p.asIdeal ∧ I ≤ q.asIdeal ∧ p.asIdeal ≤ q.asIdeal ∧
      d = pairValue M p q}

/-- The local-cohomology cutoff is the infimum of the admissible values. The
infimum of an empty set is top, and nonempty admissible sets have a minimum. -/
noncomputable def cutoff {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    WithBot ℕ∞ :=
  sInf (values I M)

end Module.LocalCohomology
