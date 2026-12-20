/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Smooth.Factorization.SmoothAt
public import ReasLib.RingTheory.Smooth.Resolution.Ideal

@[expose] public section

/-!
# Resolution of an algebra map at a prime

Resolution is owned by the algebra homomorphism whose transported singular
ideal is being improved.  This avoids rebuilding an ambient algebra structure
and scalar tower merely to name the map.
-/

universe u v w

namespace AlgHom

variable {R : Type u} {A : Type v} {Λ : Type w}
variable [CommRing R] [CommRing A] [CommRing Λ]
variable [Algebra R A] [Algebra R Λ]

/-- A resolution at a target prime is a singular resolution along its
underlying prime ideal. -/
@[stacks 07F7 "resolution witness at a prime"]
abbrev ResolutionAtPrime (φ : A →ₐ[R] Λ) (q : PrimeSpectrum Λ) :=
  AlgHom.Factorisation.Finite.Resolution φ q.asIdeal

namespace ResolutionAtPrime

variable {φ : A →ₐ[R] Λ} {q : PrimeSpectrum Λ}

end ResolutionAtPrime

/-- Situation 16.9.1 (Tag 07F7): an `R`-algebra map is resolvable at a
target prime if it admits a concrete resolution witness there. -/
@[stacks 07F7 "resolvable at a prime"]
def ResolvableAtPrime (φ : A →ₐ[R] Λ) (q : PrimeSpectrum Λ) : Prop :=
  Nonempty (ResolutionAtPrime φ q)

namespace ResolutionAtPrime

end ResolutionAtPrime

namespace ResolvableAtPrime

end ResolvableAtPrime

end AlgHom
