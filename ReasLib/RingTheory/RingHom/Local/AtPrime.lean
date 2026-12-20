/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.AtPrime

@[expose] public section

/-!
# Finite Presentation and Flatness at a Prime

This leaf owns pointwise principal-open finite-presentation and local-ring
flatness predicates for arbitrary commutative ring homomorphisms.

@stack 00QT
@stack 07FH
@stack 00SC
@stack 00SY
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The local source ring at the contraction of a target prime. -/
@[stacks 07FH "source local ring at a target prime"]
abbrev sourceLocalRingAt (f : R →+* S) (q : PrimeSpectrum S) : Type u :=
  Localization.AtPrime (PrimeSpectrum.comap f q).asIdeal

/-- The map between the source and target local rings induced by a ring
homomorphism at a target prime. -/
@[stacks 07FH "map on local rings at a target prime"]
noncomputable def localRingHomAt (f : R →+* S) (q : PrimeSpectrum S) :
    f.sourceLocalRingAt q →+* Localization.AtPrime q.asIdeal :=
  Localization.localRingHom (PrimeSpectrum.comap f q).asIdeal q.asIdeal f rfl

namespace localRingHomAt

/-- The canonical map between the source and target localizations is local. -/
@[stacks 07FH "localized ring map is local"]
instance instIsLocalHom (f : R →+* S) (q : PrimeSpectrum S) :
    IsLocalHom (f.localRingHomAt q) :=
  Localization.isLocalHom_localRingHom
    (PrimeSpectrum.comap f q).asIdeal q.asIdeal f rfl

end localRingHomAt

namespace LocalTarget

variable {A : Type u} {B : Type v}
variable [CommSemiring A] [CommSemiring B] [IsLocalRing B]

end LocalTarget

/-- The extension of the kernel of a ring homomorphism to its local source
ring at a target prime. -/
@[stacks 00SC "localized kernel at a target prime"]
noncomputable def localKernelIdealAt (f : R →+* S) (q : PrimeSpectrum S) :
    Ideal (f.sourceLocalRingAt q) :=
  Ideal.map (algebraMap R (f.sourceLocalRingAt q)) (RingHom.ker f)

namespace localKernelIdealAt

/-- A principal kernel remains principal after passing to the source local ring. -/
@[stacks 00SC "localized principal kernel"]
theorem eq_span_singleton_of_ker_eq_span
    (f : R →+* S) (q : PrimeSpectrum S) (x : R)
    (hker : RingHom.ker f = Ideal.span ({x} : Set R)) :
    f.localKernelIdealAt q =
      Ideal.span ({algebraMap R (f.sourceLocalRingAt q) x} :
        Set (f.sourceLocalRingAt q)) := by
  rw [RingHom.localKernelIdealAt, hker, Ideal.map_span]
  simp only [Set.image_singleton]

end localKernelIdealAt

/-- The quotient of the local source ring by the localized kernel of a ring
homomorphism at a target prime. -/
@[stacks 00SY "local source quotient by the localized kernel"]
abbrev localQuotientAt (f : R →+* S) (q : PrimeSpectrum S) : Type u :=
  f.sourceLocalRingAt q ⧸ f.localKernelIdealAt q

/-- A ring homomorphism is of finite presentation at a target prime when it is
of finite presentation on a principal-open neighbourhood of that prime. -/
@[stacks 00SY "finite presentation at a prime"]
def FinitePresentationAt (f : R →+* S) (q : PrimeSpectrum S) : Prop :=
  AtPrime (fun g ↦ g.FinitePresentation) f q

namespace FinitePresentationAt

end FinitePresentationAt

/-- A ring homomorphism is flat at a target prime when the induced map between
the local rings at the contracted and target primes is flat. -/
@[stacks 00SY "flatness at a prime"]
def FlatAt (f : R →+* S) (q : PrimeSpectrum S) : Prop :=
  (f.localRingHomAt q).Flat

namespace FinitePresentation

end FinitePresentation

namespace Flat

end Flat

end RingHom
